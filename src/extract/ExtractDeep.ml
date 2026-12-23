(** Deep printing mode for the Lean backend (CLI option [-deep]).

    For every transparent function declaration [f], we print:
    - a term
      [f.deep : Aeneas.Deep.Expr TypeName FunName GlobalName σ [input types]
       output_ty] which constructs the AST of the body of [f] (the AST is
      defined in [backends/lean/Aeneas/Deep/Basic.lean]);
    - a theorem [f.deep_eq] stating that the denotation of [f.deep] is [f].

    The deep AST is "deep structure, shallow leaves": binders, applications,
    conditionals, monadic binds, loops, the primitive operations and the
    constructors, projections and matches of the ADTs of the crate are
    first-order constructors, while the remaining leaves (function calls,
    globals, ...) are shallow Lean terms. We print those leaves with the regular
    (shallow) printer, eta-expanded over their arguments: a call [f x y] is
    printed as
    {[
      (.app (.app (.leaf (.fn "f") TY (fun (x : T1) (y : T2) => (f x y : T))) x') y')
    ]}
    where [x'] and [y'] are the deep terms of the arguments and [TY] the
    descriptor of the type of [f]. This guarantees that the denotation of the
    deep term reduces (by beta) to exactly the term produced by the shallow
    printer, which is what makes the theorem provable by reflexivity (the
    [deep_rfl] tactic).

    Types are printed as descriptors ([Aeneas.Deep.Ty TypeName]) over a
    crate-level enumeration [TypeName] of the type declarations, which we
    generate at the beginning of the deep section together with the instances
    describing the types (Lean type, variants, constructors, projectors,
    eliminators): see {!extract_type_names}. The types which the descriptors can
    not express (trait-associated types, raw pointers, types with trait clauses,
    ...) are turned into type variables of the deep term: the type environment
    of a deep term lists the type parameters of the definition, followed by
    those extra types (see {!deep_tyenv}).

    Constructs which are not supported (matches with a default branch, literal
    patterns, etc.) are printed through the [Expr.shallow] escape hatch: the
    whole sub-expression is printed shallowly, as a function of the environment.
    The coverage is thus total from the start, and the precision of the deep
    terms can be improved incrementally. *)

open Pure
open PureUtils
open Extract
module F = Format

(** The deep printing environment: the free variables bound in the current
    scope, most recently bound first. The position of a variable in the list is
    its de Bruijn index. *)
type denv = fvar_id list

let deep_prefix = "Aeneas.Deep."

(** The name of the generated enumeration of the type names of the crate *)
let type_name_enum = "TypeName"

let denv_index (span : Meta.span) (env : denv) (id : fvar_id) : int =
  let rec find i env =
    match env with
    | [] ->
        [%craise] span
          ("Unbound variable in the deep term: " ^ FVarId.to_string id)
    | id' :: env -> if id' = id then i else find (i + 1) env
  in
  find 0 env

(** Print a de Bruijn index: [.zero], [(.succ (.succ .zero))], ... *)
let extract_var_index (fmt : F.formatter) (i : int) : unit =
  for _ = 1 to i do
    F.pp_print_string fmt "(.succ "
  done;
  F.pp_print_string fmt ".zero";
  for _ = 1 to i do
    F.pp_print_string fmt ")"
  done

(** Print a de Bruijn variable: [(.var (.succ (.succ .zero)))] *)
let extract_deep_var (fmt : F.formatter) (i : int) : unit =
  F.pp_print_string fmt "(.var ";
  extract_var_index fmt i;
  F.pp_print_string fmt ")"

(** Escape a string so that it can be printed between double quotes *)
let lean_string_literal (s : string) : string = "\"" ^ String.escaped s ^ "\""

(** Is this a type we extract as a tuple (a tuple or a tuple struct)? The
    builtin types are never tuples, whatever their Rust declaration (e.g.
    [alloc::alloc::Global] is a unit struct, but its Lean model is a named
    type). *)
let type_is_tuple_like (ctx : extraction_ctx) (ty : ty) : bool =
  match ty with
  | TAdt (TTuple, _) -> true
  | TAdt ((TAdtId decl_id as id), _) ->
      (match TypeDeclId.Map.find_opt decl_id ctx.trans_types with
        | Some { builtin_info = Some _; _ } -> false
        | _ -> true)
      && type_decl_from_type_id_is_tuple_struct
           ctx.trans_ctx.type_ctx.type_infos id
  | _ -> false

(** The index of the first element of a list satisfying a predicate *)
let list_index (f : 'a -> bool) (l : 'a list) : int option =
  let rec go i l =
    match l with
    | [] -> None
    | x :: l -> if f x then Some i else go (i + 1) l
  in
  go 0 l

(** [Some (List.map f l)] if [f] succeeds on all the elements, [None] otherwise
*)
let list_map_opt (f : 'a -> 'b option) (l : 'a list) : 'b list option =
  let l = List.map f l in
  if List.for_all Option.is_some l then Some (List.map Option.get l) else None

(** The deep scalar type of an integer type: [(.u .U32)], [(.i .I32)], ... *)
let scalar_ty_str (ty : integer_type) : string =
  if Scalars.integer_type_is_signed ty then "(.i ." ^ int_name ty ^ ")"
  else "(.u ." ^ int_name ty ^ ")"

(** {1 The closed world of types} *)

(** A type declaration of the closed world (a constructor of [TypeName]) *)
type closed_type_info = {
  ctor_name : string;  (** The constructor of [TypeName] (crate types) *)
  ref : string;
      (** The type as an [Aeneas.Deep.TypeRef]: [(.crate TypeName.X)] or
          [(.builtin .option)] *)
  is_builtin : bool;
      (** Is it one of the builtin types the library describes (see
          {!builtin_type_refs})? Those are not in [TypeName] and their instances
          come from the library. *)
  decl : type_decl;
  mutable has_variants : bool;
      (** Do we describe the variants of the type and generate its
          constructor/projector/eliminator instances? False for the opaque types
          and for the types whose fields have types we can't describe. *)
  keep_types : bool list option;
      (** The filter on the type arguments (builtin types may drop some of their
          parameters, for instance the allocator of [Vec]) *)
}

(** Is the descriptor of the type read from its Lean model? An opaque type of
    the crate's enumeration (the type of another crate, which the user defines
    in Lean) without parameters: its descriptor is the constant [TypeName.X.ty],
    defined with [deep_model_ty%] ([Aeneas/Deep/Model.lean]) as the descriptor
    of the model when the model is a definition of a described type (a tuple
    struct with one field, which Aeneas translates to an alias of the field's
    type), and as the opaque type otherwise. *)
let type_has_model_ty (info : closed_type_info) : bool =
  (not info.is_builtin)
  && info.decl.kind = Opaque
  && info.decl.builtin_info = None
  && info.decl.generics.types = []
  && info.decl.generics.const_generics = []

(** Are the variants of the type read from its Lean model? An opaque type of the
    crate's enumeration (the type of another crate, which the user defines in
    Lean): its variants, its eliminator and its instances are printed as the
    elaborators [deep_model_variants%], [deep_model_elim%] and
    [deep_model_instances%] ([Aeneas/Deep/Model.lean]), which describe the type
    from its model when the model is an inductive type with described fields (a
    structure with named fields), and leave it opaque otherwise. The terms of
    the crate never build or match a value of such a type: the models of the
    external functions do. *)
let type_has_model_variants (info : closed_type_info) : bool =
  (not info.is_builtin)
  && info.decl.kind = Opaque
  && info.decl.builtin_info = None
  && info.decl.generics.const_generics = []

(** The closed world of the crate being extracted, computed by
    {!extract_type_names} at the beginning of the deep section (the printer is
    not reentrant, like the shallow printer's global configuration). *)
let closed_world : closed_type_info TypeDeclId.Map.t ref =
  ref (TypeDeclId.Map.of_list [])

let closed_type_info (id : TypeDeclId.id) : closed_type_info option =
  TypeDeclId.Map.find_opt id !closed_world

(** The type arguments actually printed for an ADT (see [keep_types]) *)
let filter_type_args (keep : bool list option) (l : 'a list) : 'a list =
  match keep with
  | None -> l
  | Some keep ->
      let rec go keep l =
        match (keep, l) with
        | b :: keep, x :: l -> if b then x :: go keep l else go keep l
        | _, l -> l
      in
      go keep l

(** The builtin types the library describes ([Aeneas.Deep.BuiltinTy]),
    identified by their Lean name: the constructor of [BuiltinTy], and whether
    the library describes their variants (constructors, projectors and
    eliminator). The other builtin types are in the crate's enumeration of type
    names, without variants. *)
let builtin_type_refs : (string * string * bool) list =
  [
    ("Option", ".option", true);
    ("alloc.vec.Vec", ".vec", false);
    ("core.ops.range.Range", ".range", true);
    ("Ordering", ".ordering", true);
    ("core.iter.adapters.rev.Rev", ".rev", false);
    ("core.iter.adapters.step_by.StepBy", ".stepBy", false);
    ("core.slice.iter.Iter", ".sliceIter", false);
  ]

(** The builtin functions the library describes ([Aeneas.Deep.Prim]), identified
    by their Lean name (the pure builtins of the translation, like [toResult] or
    the array accessors, are handled separately). *)
let prim_table : (string * string) list =
  [
    ("Array.repeat", ".arrayRepeat");
    ("Array.to_slice", ".arrayToSlice");
    ("Slice.len", ".sliceLen");
    ("alloc.vec.Vec.len", ".vecLen");
    ("alloc.vec.Vec.push", ".vecPush");
    ("alloc.vec.Vec.new", ".vecNew");
    ("alloc.vec.Vec.index", ".vecIndex");
    ("alloc.vec.Vec.index_mut", ".vecIndexMut");
    ("core.iter.range.IteratorRange.next", "(.rangeNext .Usize)");
    ("core.iter.traits.iterator.Iterator.rev.trait_default", ".rangeRevUsize");
    ( "core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next",
      ".revRangeNextUsize" );
    ( "core.iter.traits.iterator.Iterator.step_by.trait_default",
      ".rangeStepByUsize" );
    ("core.iter.adapters.step_by.IteratorStepBy.next", ".stepByRangeNextUsize");
    ("core.slice.Slice.iter", ".sliceIter");
    ( "SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter",
      ".sliceIntoIter" );
    ( "SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter",
      ".arrayIntoIter" );
    ("core.slice.iter.IteratorSliceIter.next", ".sliceIterNext");
    ("core.cmp.impls.OrdIsize.cmp", "(.cmp .Isize)");
    ("core.cmp.impls.OrdI8.cmp", "(.cmp .I8)");
    ("core.cmp.impls.OrdI16.cmp", "(.cmp .I16)");
    ("core.cmp.impls.OrdI32.cmp", "(.cmp .I32)");
    ("core.cmp.impls.OrdI64.cmp", "(.cmp .I64)");
    ("core.num.U8.div_ceil", "(.divCeil .U8)");
    ("core.num.U16.div_ceil", "(.divCeil .U16)");
    ("core.num.U32.div_ceil", "(.divCeil .U32)");
    ("core.num.U64.div_ceil", "(.divCeil .U64)");
    ("core.num.U128.div_ceil", "(.divCeil .U128)");
    ("core.num.Usize.div_ceil", "(.divCeil .Usize)");
    ("core.num.U8.to_le_bytes", "(.toLeBytes .U8)");
    ("core.num.U16.to_le_bytes", "(.toLeBytes .U16)");
    ("core.num.U32.to_le_bytes", "(.toLeBytes .U32)");
    ("core.num.U64.to_le_bytes", "(.toLeBytes .U64)");
    ("core.num.U128.to_le_bytes", "(.toLeBytes .U128)");
    ("core.num.U8.from_le_bytes", "(.fromLeBytes .U8)");
    ("core.num.U16.from_le_bytes", "(.fromLeBytes .U16)");
    ("core.num.U32.from_le_bytes", "(.fromLeBytes .U32)");
    ("core.num.U64.from_le_bytes", "(.fromLeBytes .U64)");
    ("core.num.U128.from_le_bytes", "(.fromLeBytes .U128)");
  ]

(** A primitive modelled at fixed trait instances ([Vec::index] at a [usize]
    index, the iterators over [Range<usize>]): a call at another instance stays
    a leaf *)
type prim_spec = {
  impls : string list;
      (** The trait instances the call must be at, in the order of the trait
          clauses of the builtin *)
  keep_targs : int;
      (** The number of type arguments the primitive keeps (the others are fixed
          by the instances) *)
  signature : (string list * string) option;
      (** For a primitive at a single instance, the instantiated signature the
          call must have, as deep descriptors *)
}

let d_usize = "(.scalar (.u .Usize))"
let d_range_usize = "(.adt (.builtin .range) [" ^ d_usize ^ "] [])"
let d_option_usize = "(.adt (.builtin .option) [" ^ d_usize ^ "] [])"
let d_rev_range = "(.adt (.builtin .rev) [" ^ d_range_usize ^ "] [])"
let d_step_by_range = "(.adt (.builtin .stepBy) [" ^ d_range_usize ^ "] [])"
let d_result t = "(.result " ^ t ^ ")"
let d_pair a b = "(.tuple [" ^ a ^ ", " ^ b ^ "])"
let impl_range = "core.iter.traits.iterator.IteratorRange"
let impl_range_de = "core.ops.range.Range.Insts.DoubleEndedIterator"

(** The primitives at fixed trait instances, keyed by the extraction name of the
    builtin *)
let prim_required_impl : (string * prim_spec) list =
  [
    ( "alloc.vec.Vec.index",
      {
        impls = [ "core.slice.index.SliceIndexUsizeSlice" ];
        keep_targs = 1;
        signature = None;
      } );
    ( "alloc.vec.Vec.index_mut",
      {
        impls = [ "core.slice.index.SliceIndexUsizeSlice" ];
        keep_targs = 1;
        signature = None;
      } );
    ( "core.iter.range.IteratorRange.next",
      {
        impls = [ "core.iter.range.StepUsize" ];
        keep_targs = 0;
        signature =
          Some
            ([ d_range_usize ], d_result (d_pair d_option_usize d_range_usize));
      } );
    ( "core.iter.traits.iterator.Iterator.rev.trait_default",
      {
        impls = [ impl_range; impl_range_de ];
        keep_targs = 0;
        signature = Some ([ d_range_usize ], d_result d_rev_range);
      } );
    ( "core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next",
      {
        impls = [ impl_range_de ];
        keep_targs = 0;
        signature =
          Some ([ d_rev_range ], d_result (d_pair d_option_usize d_rev_range));
      } );
    ( "core.iter.traits.iterator.Iterator.step_by.trait_default",
      {
        impls = [ impl_range ];
        keep_targs = 0;
        signature = Some ([ d_range_usize; d_usize ], d_result d_step_by_range);
      } );
    ( "core.iter.adapters.step_by.IteratorStepBy.next",
      {
        impls = [ impl_range ];
        keep_targs = 0;
        signature =
          Some
            ( [ d_step_by_range ],
              d_result (d_pair d_option_usize d_step_by_range) );
      } );
  ]

(** The name of the generated enumerations of the function and global names *)
let fun_name_enum = "FunName"

let global_name_enum = "GlobalName"

(** A Lean name as a constructor of one of the generated enumerations: the dots
    are replaced by underscores *)
let name_ctor (enum : string) (name : string) : string =
  let is_ident_char (c : char) =
    (c >= 'a' && c <= 'z')
    || (c >= 'A' && c <= 'Z')
    || (c >= '0' && c <= '9')
    || c = '_' || c = '\''
  in
  (* Lean names may contain quoted components ([«x86_64-tables»]): we keep
     only the identifier characters *)
  let name = String.map (fun c -> if is_ident_char c then c else '_') name in
  enum ^ "." ^ name

(** The constructor of [TypeName] for a type declaration *)
let type_name_ctor (name : string) : string = name_ctor type_name_enum name

(** A function of the closed world (a constructor of [FunName]) *)
type closed_fun_info = {
  fun_ctor : string;  (** The constructor of [FunName] (crate functions) *)
  fun_ref : string;
      (** The function as an [Aeneas.Deep.FunRef]: [(.crate FunName.f)] or
          [(.prim .vecLen)] *)
  is_prim : bool;
  prim_impl : prim_spec option;
      (** The trait instance the primitive requires (see {!prim_required_impl})
      *)
  keep_fun_types : bool list option;
      (** The filter on the type arguments of the calls (builtin functions may
          drop some of their parameters) *)
  fun_decl : fun_decl;
  loop : (LoopId.id * bool) option;
}

(** The closed world of functions, keyed by the function id and the loop
    information (see {!regular_fun_id}), computed by {!extract_closed_world} *)
let fun_world : (int * (int * bool) option, closed_fun_info) Hashtbl.t =
  Hashtbl.create 64

(** The wrapping operation of the integers this function is, if it is one
    ([core::num::{u64}::wrapping_sub], ...): the operation of [ScalarBitop] *)
let wrapping_builtin (ctx : extraction_ctx) (fid : FunDeclId.id) : string option =
  match FunDeclId.Map.find_opt fid ctx.trans_funs with
  | Some { f = { builtin_info = Some bi; _ }; _ } -> (
      match String.split_on_char '.' bi.extract_name with
      | [ "core"; "num"; _; op ] -> (
          match op with
          | "wrapping_add" -> Some "wadd"
          | "wrapping_sub" -> Some "wsub"
          | "wrapping_mul" -> Some "wmul"
          | _ -> None)
      | _ -> None)
  | _ -> None

(** Is this function the builtin with this extraction name? *)
let is_builtin_fun (ctx : extraction_ctx) (fid : FunDeclId.id) (name : string) :
    bool =
  match FunDeclId.Map.find_opt fid ctx.trans_funs with
  | Some tr -> (
      match tr.f.builtin_info with
      | Some bi -> bi.extract_name = name
      | None -> false)
  | None -> false

(** Is a call at the trait instances its primitive requires (if any)? *)
let prim_impl_matches (span : Meta.span) (ctx : extraction_ctx)
    (info : closed_fun_info) (generics : generic_args) : bool =
  match info.prim_impl with
  | None -> true
  | Some spec ->
      List.length generics.trait_refs = List.length spec.impls
      && List.for_all2
           (fun (tr : trait_ref) impl_name ->
             match tr.trait_id with
             | TraitImpl (id, _) -> (
                 try ctx_get_trait_impl span id ctx = impl_name
                 with Errors.CFailure _ -> false)
             | _ -> false)
           generics.trait_refs spec.impls

(** The name of the trait implementation a trait reference refers to, with its
    generic arguments *)
let trait_ref_impl (span : Meta.span) (ctx : extraction_ctx) (tr : trait_ref) :
    (string * generic_args) option =
  match tr.trait_id with
  | TraitImpl (id, generics) -> (
      try Some (ctx_get_trait_impl span id ctx, generics)
      with Errors.CFailure _ -> None)
  | _ -> None

(** [IndexMut::index_mut] on an array at a [Range<usize>]
    ([core.array.Array.index_mut] at [IndexMutSlice SliceIndexRangeUsizeSlice]):
    the mutable sub-slice *)
let is_range_index_mut (span : Meta.span) (ctx : extraction_ctx)
    (fid : FunDeclId.id) (generics : generic_args) : bool =
  match generics.trait_refs with
  | [ tr ] when is_builtin_fun ctx fid "core.array.Array.index_mut" -> (
      match trait_ref_impl span ctx tr with
      | Some ("core.ops.index.IndexMutSlice", { trait_refs = [ tr' ]; _ }) -> (
          match trait_ref_impl span ctx tr' with
          | Some ("core.slice.index.SliceIndexRangeUsizeSlice", _) -> true
          | _ -> false)
      | _ -> false)
  | _ -> false

(** [Range<T>::next] at the [Step] instance of an unsigned type [T]
    ([core.iter.range.IteratorRange.next core.iter.range.StepU32]): the
    descriptor of [T] ([UScalarTy]) *)
let range_next_ty (span : Meta.span) (ctx : extraction_ctx) (fid : FunDeclId.id)
    (generics : generic_args) : string option =
  match generics.trait_refs with
  | [ tr ] when is_builtin_fun ctx fid "core.iter.range.IteratorRange.next"
    -> (
      match trait_ref_impl span ctx tr with
      | Some (impl, _) -> (
          let prefix = "core.iter.range.Step" in
          let n = String.length prefix in
          if String.length impl > n && String.sub impl 0 n = prefix then
            match String.sub impl n (String.length impl - n) with
            | ("Usize" | "U8" | "U16" | "U32" | "U64" | "U128") as ty -> Some ty
            | _ -> None
          else None)
      | None -> None)
  | _ -> None

(** [Ord::min] on a scalar type ([core.cmp.impls.OrdUsize.min], pure) *)
let is_scalar_min (ctx : extraction_ctx) (fid : FunDeclId.id) : bool =
  match FunDeclId.Map.find_opt fid ctx.trans_funs with
  | Some { f = { builtin_info = Some bi; _ }; _ } -> (
      match String.split_on_char '.' bi.extract_name with
      | [ "core"; "cmp"; "impls"; impl; "min" ] ->
          String.length impl > 3 && String.sub impl 0 3 = "Ord"
      | _ -> false)
  | _ -> false

(** The ranges at which the library describes the indexing of a slice *)
type range_index = RangeUsize | RangeFull

(** [Index::index] on a slice ([core.slice.index.Slice.index] at an instance of
    [SliceIndex]) or on an array ([core.array.Array.index] at [IndexSlice] of
    one) at a [Range<usize>] or at [RangeFull]: the range *)
let range_index (span : Meta.span) (ctx : extraction_ctx) (fid : FunDeclId.id)
    (generics : generic_args) : range_index option =
  let range (tr : trait_ref) =
    match trait_ref_impl span ctx tr with
    | Some ("core.slice.index.SliceIndexRangeUsizeSlice", _) -> Some RangeUsize
    | Some ("core.slice.index.SliceIndexRangeFullSlice", _) -> Some RangeFull
    | _ -> None
  in
  match generics.trait_refs with
  | [ tr ] when is_builtin_fun ctx fid "core.slice.index.Slice.index" -> range tr
  | [ tr ] when is_builtin_fun ctx fid "core.array.Array.index" -> (
      match trait_ref_impl span ctx tr with
      | Some ("core.ops.index.IndexSlice", { trait_refs = [ tr' ]; _ }) ->
          range tr'
      | _ -> None)
  | _ -> None

let fun_world_key (id : FunDeclId.id) (lp : (LoopId.id * bool) option) :
    int * (int * bool) option =
  (FunDeclId.to_int id, Option.map (fun (lp, b) -> (LoopId.to_int lp, b)) lp)

let closed_fun_info (id : FunDeclId.id) (lp : (LoopId.id * bool) option) :
    closed_fun_info option =
  Hashtbl.find_opt fun_world (fun_world_key id lp)

(** An instance of the closed world: a function with trait clauses at closed
    type arguments and trait instances. It is a constructor of [FunName] of its
    own, named after the function and the arguments, whose implementation is
    the function at these arguments. The call sites refer to it through
    [deep_unfold%], after the Lean definition of the function. Its body:
    - for a function of the crate (or one of its loops), the body of the
      function at the arguments ([inst_body]), whose deep term the printer
      writes ({!extract_instances_deep});
    - for an opaque function (a function of another crate, which the user
      declares in Lean, or a builtin which takes a closure), a model given by
      the user (a deep term of that name), if any. *)
type fun_instance = {
  inst_ctor : string;  (** The constructor of [FunName] *)
  inst_name : string;
      (** The Lean name of the instance, relative to the crate: the name of the
          function, then the arguments ([inst_ctor] is this name, as an
          identifier) *)
  inst_fid : FunDeclId.id;
  inst_lp : (LoopId.id * bool) option;
  inst_generics : generic_args;
  inst_inputs : ty list;  (** The signature at the arguments *)
  inst_output : ty;
  inst_body : fun_body option;
      (** The body at the arguments (opened, the methods of the trait instances
          resolved), for a function of the crate *)
}

(** The instances, by constructor, and in order of discovery *)
let fun_instances : (string, fun_instance) Hashtbl.t = Hashtbl.create 16

let fun_instances_order : fun_instance list ref = ref []

(** A short name of a closed type, for the name of an instance *)
let rec instance_ty_name (span : Meta.span) (ctx : extraction_ctx) (ty : ty) :
    string option =
  match ty with
  | TLiteral ((TInt _ | TUInt _) as lty) ->
      Some (String.lowercase_ascii (int_name (literal_as_integer lty)))
  | TLiteral TBool -> Some "bool"
  | TAdt
      ( TBuiltin TArray,
        { types = [ elem ]; const_generics = [ CgValue (VScalar n) ]; _ } ) ->
      Option.map
        (fun e -> "array" ^ Z.to_string (Scalars.get_val n) ^ "_" ^ e)
        (instance_ty_name span ctx elem)
  | TAdt (TBuiltin TSlice, { types = [ elem ]; _ }) ->
      Option.map (fun e -> "slice_" ^ e) (instance_ty_name span ctx elem)
  | TAdt
      (TAdtId id, { types = []; const_generics = []; trait_refs = []; _ }) -> (
      try Some (ctx_get_type (Some span) (TAdtId id) ctx)
      with Errors.CFailure _ -> None)
  | _ -> None

(** The name of a literal const generic *)
let instance_cg_name (cg : const_generic) : string option =
  match cg with
  | CgValue (VScalar n) -> Some (Z.to_string (Scalars.get_val n))
  | _ -> None

(** The name of a trait instance: the implementation, followed by its arguments
    if it has some (a blanket implementation at a type) *)
let rec instance_impl_name (span : Meta.span) (ctx : extraction_ctx)
    (tr : trait_ref) : string option =
  match tr.trait_id with
  | TraitImpl (id, generics) -> (
      let impl =
        try Some (ctx_get_trait_impl span id ctx)
        with Errors.CFailure _ -> None
      in
      match
        ( impl,
          list_map_opt (instance_ty_name span ctx) generics.types,
          list_map_opt instance_cg_name generics.const_generics,
          list_map_opt (instance_impl_name span ctx) generics.trait_refs )
      with
      | Some impl, Some types, Some cgs, Some impls ->
          Some (String.concat "_" ((impl :: types) @ cgs @ impls))
      | _ -> None)
  | _ -> None

(** The name of the instance of a function (or of one of its loops) at generic
    arguments, if the arguments have names (closed types, literal const
    generics, trait instances), relative to the crate: the name of the
    function, then the arguments as an identifier. With the constructor of
    [FunName]. *)
let fun_instance_names (span : Meta.span) (ctx : extraction_ctx)
    (fid : FunDeclId.id) (lp : (LoopId.id * bool) option)
    (generics : generic_args) : (string * string) option =
  let name =
    try Some (ctx_get_local_function span fid lp ctx)
    with Errors.CFailure _ -> None
  in
  let types = list_map_opt (instance_ty_name span ctx) generics.types in
  let cgs = list_map_opt instance_cg_name generics.const_generics in
  let impls =
    list_map_opt (instance_impl_name span ctx) generics.trait_refs
  in
  match (name, types, cgs, impls) with
  | Some name, Some types, Some cgs, Some (_ :: _ as impls) ->
      let args = types @ cgs in
      let suffix =
        (if args = [] then "" else "__" ^ String.concat "_" args)
        ^ "__" ^ String.concat "_" impls
      in
      (* The suffix as an identifier, as [name_ctor] writes the constructor *)
      let ctor = name_ctor fun_name_enum (name ^ suffix) in
      let ident_suffix =
        String.sub ctor
          (String.length ctor - String.length suffix)
          (String.length suffix)
      in
      Some (ctor, name ^ ident_suffix)
  | _ -> None

(** The constructor of [FunName] of an instance *)
let fun_instance_ctor (span : Meta.span) (ctx : extraction_ctx)
    (fid : FunDeclId.id) (lp : (LoopId.id * bool) option)
    (generics : generic_args) : string option =
  Option.map fst (fun_instance_names span ctx fid lp generics)

(** The instance of the closed world a call refers to, if any *)
let fun_instance_of (span : Meta.span) (ctx : extraction_ctx)
    (fid : FunDeclId.id) (lp : (LoopId.id * bool) option)
    (generics : generic_args) : fun_instance option =
  Option.bind (fun_instance_ctor span ctx fid lp generics) (fun c ->
      Hashtbl.find_opt fun_instances c)

(** The declaration of a function or of one of its loops *)
let fun_decl_of_loop (ctx : extraction_ctx) (fid : FunDeclId.id)
    (lp : (LoopId.id * bool) option) : fun_decl option =
  match FunDeclId.Map.find_opt fid ctx.trans_funs with
  | None -> None
  | Some trans -> (
      match lp with
      | None -> Some trans.f
      | Some (lp, false) -> List.nth_opt trans.loops (LoopId.to_int lp)
      | Some (lp, true) -> List.nth_opt trans.bodies (LoopId.to_int lp))

(** Resolve the calls to the methods of trait implementations: the call of a
    method of a trait instance ([inst.method], after the substitution of the
    trait clauses of an instance) is the call of the function the
    implementation gives for the method, at the arguments of the
    implementation. Only for the methods without generic parameters of their
    own. *)
let resolve_trait_methods (ctx : extraction_ctx) (e : texpr) : texpr =
  let visitor =
    object
      inherit [_] map_expr as super

      method! visit_qualif env q =
        let q = super#visit_qualif env q in
        match q.id with
        | FunOrOp (Fun (FromLlbc (TraitMethod (tr, method_id), None)))
          when q.generics.types = []
               && q.generics.const_generics = []
               && q.generics.trait_refs = [] -> (
            match tr.trait_id with
            | TraitImpl (impl_id, impl_args) -> (
                match TraitImplId.Map.find_opt impl_id ctx.trans_trait_impls with
                | Some impl -> (
                    match
                      List.find_opt
                        (fun (mid, _, _) -> mid = method_id)
                        impl.methods
                    with
                    | Some (_, _, (b : fun_decl_ref binder))
                      when b.binder_generics.types = []
                           && b.binder_generics.const_generics = []
                           && b.binder_generics.trait_clauses = [] ->
                        let subst =
                          make_subst_from_generics impl.generics impl_args
                        in
                        {
                          id =
                            FunOrOp
                              (Fun (FromLlbc (FunId b.binder_value.fun_id, None)));
                          generics =
                            generic_args_substitute subst
                              b.binder_value.fun_generics;
                        }
                    | _ -> q)
                | None -> q)
            | _ -> q)
        | _ -> q
    end
  in
  visitor#visit_texpr () e

(** The body of a function at generic arguments: the arguments substituted,
    the methods of the trait instances resolved *)
let instance_body (ctx : extraction_ctx) (decl : fun_decl)
    (generics : generic_args) : fun_body option =
  match decl.body with
  | None -> None
  | Some body ->
      let subst = make_subst_from_generics decl.signature.generics generics in
      let visitor = new subst_visitor in
      Some
        {
          inputs = List.map (visitor#visit_tpat subst) body.inputs;
          body = resolve_trait_methods ctx (visitor#visit_texpr subst body.body);
        }

(** A global of the closed world (a constructor of [GlobalName]) *)
type closed_global_info = { global_ctor : string; global : global_decl }

let global_world : closed_global_info GlobalDeclId.Map.t ref =
  ref (GlobalDeclId.Map.of_list [])

let closed_global_info (id : GlobalDeclId.id) : closed_global_info option =
  GlobalDeclId.Map.find_opt id !global_world

(** {1 Type descriptors} *)

(** The type environment of a deep term: how the type and const-generic
    variables are mapped to the binders of the [Aeneas.Deep.TyEnv] of the term.
    The binders are the type parameters of the definition, followed by the types
    which the descriptors can not express ("escaped" types), which are
    discovered while printing the body. *)
type deep_tyenv = {
  ty_params : TypeVarId.id list;  (** The type parameters, in binding order *)
  cg_params : ConstGenericVarId.id list;
  mutable ty_escapes : ty list;  (** The escaped types, in order *)
  mutable cg_escapes : const_generic list;
  allow_escapes : bool;
      (** [false] when describing the fields of a type declaration (the
          descriptors must be closed) *)
}

let mk_deep_tyenv (generics : generic_params) (allow_escapes : bool) :
    deep_tyenv =
  {
    ty_params = List.map (fun (p : type_param) -> p.index) generics.types;
    cg_params =
      List.map
        (fun (p : const_generic_param) -> p.index)
        generics.const_generics;
    ty_escapes = [];
    cg_escapes = [];
    allow_escapes;
  }

let escape_ty (tenv : deep_tyenv) (ty : ty) : string option =
  if not tenv.allow_escapes then None
  else
    let i =
      match list_index (fun ty' -> compare_ty ty ty' = 0) tenv.ty_escapes with
      | Some i -> i
      | None ->
          tenv.ty_escapes <- tenv.ty_escapes @ [ ty ];
          List.length tenv.ty_escapes - 1
    in
    Some ("(.var " ^ string_of_int (List.length tenv.ty_params + i) ^ ")")

let escape_cg (tenv : deep_tyenv) (cg : const_generic) : string option =
  if not tenv.allow_escapes then None
  else
    let i =
      match
        list_index (fun cg' -> compare_const_generic cg cg' = 0) tenv.cg_escapes
      with
      | Some i -> i
      | None ->
          tenv.cg_escapes <- tenv.cg_escapes @ [ cg ];
          List.length tenv.cg_escapes - 1
    in
    Some ("(.var " ^ string_of_int (List.length tenv.cg_params + i) ^ ")")

(** The descriptor of a type ([Aeneas.Deep.Ty]), if it can be expressed. In a
    definition (where escapes are allowed), the inexpressible atoms become type
    variables and the result is always [Some]. *)
let rec deep_ty (span : Meta.span) (ctx : extraction_ctx) (tenv : deep_tyenv)
    (ty : ty) : string option =
  let list (l : string list) = "[" ^ String.concat ", " l ^ "]" in
  match ty with
  | TVar (Free id) -> (
      match
        list_index
          (fun id' -> TypeVarId.to_int id = TypeVarId.to_int id')
          tenv.ty_params
      with
      | Some i -> Some ("(.var " ^ string_of_int i ^ ")")
      | None -> escape_ty tenv ty)
  | TVar (Bound _) -> escape_ty tenv ty
  | TLiteral lty -> (
      match lty with
      | TInt _ | TUInt _ ->
          Some ("(.scalar " ^ scalar_ty_str (literal_as_integer lty) ^ ")")
      | TBool -> Some ".bool"
      | TChar -> Some ".char"
      | _ -> escape_ty tenv ty)
  | TAdt (TTuple, { types; _ }) -> (
      match types with
      | [] -> Some ".unit"
      | [ ty ] -> deep_ty span ctx tenv ty
      | _ ->
          Option.map
            (fun tys -> "(.tuple " ^ list tys ^ ")")
            (list_map_opt (deep_ty span ctx tenv) types))
  | TAdt (TAdtId id, generics) when type_is_tuple_like ctx ty -> (
      (* A tuple struct: the tuple of its fields *)
      match TypeDeclId.Map.find_opt id ctx.trans_types with
      | None -> escape_ty tenv ty
      | Some decl ->
          let fields =
            type_decl_get_instantiated_fields_types decl None generics
          in
          deep_ty span ctx tenv
            (TAdt (TTuple, { generics with types = fields })))
  | TAdt (TAdtId id, generics) -> (
      match closed_type_info id with
      | None -> escape_ty tenv ty
      | Some info when type_has_model_ty info -> Some (info.ctor_name ^ ".ty")
      | Some info -> (
          let types = filter_type_args info.keep_types generics.types in
          match
            ( list_map_opt (deep_ty span ctx tenv) types,
              list_map_opt (deep_cg span ctx tenv) generics.const_generics )
          with
          | Some targs, Some cargs ->
              Some
                ("(.adt " ^ info.ref ^ " " ^ list targs ^ " " ^ list cargs ^ ")")
          | _ -> escape_ty tenv ty))
  | TAdt (TBuiltin TArray, { types = [ elem ]; const_generics = [ n ]; _ }) -> (
      match (deep_ty span ctx tenv elem, deep_cg span ctx tenv n) with
      | Some elem, Some n -> Some ("(.array " ^ elem ^ " " ^ n ^ ")")
      | _ -> escape_ty tenv ty)
  | TAdt (TBuiltin TSlice, { types = [ elem ]; _ }) -> (
      match deep_ty span ctx tenv elem with
      | Some elem -> Some ("(.slice " ^ elem ^ ")")
      | None -> escape_ty tenv ty)
  | TAdt (TBuiltin TStr, _) -> Some ".str"
  | TAdt (TBuiltin TResult, { types = [ elem ]; _ }) -> (
      match deep_ty span ctx tenv elem with
      | Some elem -> Some ("(.result " ^ elem ^ ")")
      | None -> escape_ty tenv ty)
  | TAdt (TBuiltin TLoopResult, { types = [ a; b ]; _ }) -> (
      match (deep_ty span ctx tenv a, deep_ty span ctx tenv b) with
      | Some a, Some b -> Some ("(.controlFlow " ^ a ^ " " ^ b ^ ")")
      | _ -> escape_ty tenv ty)
  | TAdt (TBuiltin _, _) -> escape_ty tenv ty
  | TArrow (a, b) -> (
      match (deep_ty span ctx tenv a, deep_ty span ctx tenv b) with
      | Some a, Some b -> Some ("(.arrow " ^ a ^ " " ^ b ^ ")")
      | _ -> escape_ty tenv ty)
  | TTraitType _ | TNever | TDynTrait _ | TError -> escape_ty tenv ty

(** The descriptor of a const-generic argument ([Aeneas.Deep.CArg]) *)
and deep_cg (_span : Meta.span) (_ctx : extraction_ctx) (tenv : deep_tyenv)
    (cg : const_generic) : string option =
  match cg with
  | CgValue (VScalar sv) ->
      Some ("(.lit " ^ Z.to_string (Scalars.get_val sv) ^ " (by decide))")
  | CgVar (Free id) -> (
      match
        list_index
          (fun id' ->
            ConstGenericVarId.to_int id = ConstGenericVarId.to_int id')
          tenv.cg_params
      with
      | Some i -> Some ("(.var " ^ string_of_int i ^ ")")
      | None -> escape_cg tenv cg)
  | _ -> escape_cg tenv cg

(** The descriptor of a type, in a definition (always succeeds) *)
let deep_ty_def (span : Meta.span) (ctx : extraction_ctx) (tenv : deep_tyenv)
    (ty : ty) : string =
  [%unwrap_with_span] span (deep_ty span ctx tenv ty)
    "Could not compute the type descriptor"

(** Print the type environment of a deep term:
    [⟨[T1, ..., Tn, ESC1, ...], [N1, ..., CESC1, ...]⟩] *)
let extract_deep_tyenv (span : Meta.span) (ctx : extraction_ctx)
    (fmt : F.formatter) (tenv : deep_tyenv) : unit =
  let sep () =
    F.pp_print_string fmt ",";
    F.pp_print_space fmt ()
  in
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt "⟨[";
  Collections.List.iter_link sep
    (fun id -> F.pp_print_string fmt (ctx_get_type_var span Item id ctx))
    tenv.ty_params;
  if tenv.ty_params <> [] && tenv.ty_escapes <> [] then sep ();
  Collections.List.iter_link sep
    (fun ty ->
      extract_ty span ctx fmt TypeDeclId.TreeSet.empty ~inside:false ty)
    tenv.ty_escapes;
  F.pp_print_string fmt "],";
  F.pp_print_space fmt ();
  F.pp_print_string fmt "[";
  Collections.List.iter_link sep
    (fun id ->
      F.pp_print_string fmt (ctx_get_const_generic_var span Item id ctx))
    tenv.cg_params;
  if tenv.cg_params <> [] && tenv.cg_escapes <> [] then sep ();
  Collections.List.iter_link sep
    (fun cg -> extract_const_generic span ctx fmt ~inside:false cg)
    tenv.cg_escapes;
  F.pp_print_string fmt "]⟩";
  F.pp_close_box fmt ()

(** Print the type and const-generic arguments of an ADT, as descriptors:
    [[T1, T2] [N1]] *)
let deep_adt_args (span : Meta.span) (ctx : extraction_ctx) (tenv : deep_tyenv)
    (info : closed_type_info) (generics : generic_args) : string =
  let list (l : string list) = "[" ^ String.concat ", " l ^ "]" in
  let types = filter_type_args info.keep_types generics.types in
  list (List.map (deep_ty_def span ctx tenv) types)
  ^ " "
  ^ list
      (List.map
         (fun cg ->
           [%unwrap_with_span] span (deep_cg span ctx tenv cg)
             "Could not compute the const-generic descriptor")
         generics.const_generics)

(** {1 The closed world: the enumeration of the type names and its instances} *)

let type_decl_variants_fields (decl : type_decl) : field list list =
  match decl.kind with
  | Struct fields -> [ fields ]
  | Enum variants -> List.map (fun (v : variant) -> v.fields) variants
  | Opaque -> []

(** The eliminator of a type with variants: its [casesOn] with a constant
    motive, the alternatives being the components of the nested pairs
    [Aeneas.Deep.Alts] *)
let elim_body (name : string) (decl : type_decl) : string =
  let alts =
    List.mapi
      (fun i _ ->
        "alts" ^ String.concat "" (List.init i (fun _ -> ".2")) ^ ".1")
      (type_decl_variants_fields decl)
  in
  "fun x alts => " ^ name ^ ".casesOn x " ^ String.concat " " alts

(** Compute the closed world and print it at the beginning of the deep section.
    The types:
    {[
      inductive TypeName where
        | Foo
        | Bar

      instance : Aeneas.Deep.TypeNames TypeName where
        denote
          | .Foo, ρ => Foo (Aeneas.Deep.tyAt ρ.types 0)
          | .Bar, _ => Bar
        variants
          | .Foo => [[.var 0, .adt TypeName.Foo [.var 0] []], []]
          | .Bar => []

      instance : Aeneas.Deep.ElimFn TypeName TypeName.Foo :=
        { elim := fun _ => fun x alts => Foo.casesOn x alts.1 alts.2.1 }
      instance : Aeneas.Deep.CtorFn TypeName TypeName.Foo 0 := { ctor := fun _ => fun a0 a1 => Foo.Cons a0 a1 }
      ...
    ]}
    The instances are structure instances so that the laws of the classes
    (`elim_map`, `elim_ctor`, `proj_elim`), which have default proofs, are
    filled in; the eliminator comes first because the laws of the others refer
    to it.
    {[
    
    ]}
    The closed world contains all the type declarations (local, builtin and
    opaque) except the tuple structs (which are tuples) and the types with trait
    clauses (we don't describe trait instances). The variants are described, and
    the instances generated, for the inductive types whose field types can all
    be described.

    Then the functions and the globals:
    {[
      inductive FunName where
        | foo
        | bar_loop

      instance : Aeneas.Deep.FunNames FunName TypeName where
        defs
          | FunName.foo => ⟨⟨[(.var 0)], (.result (.var 0))⟩, fun ρ => @foo (Aeneas.Deep.tyAt ρ.types 0)⟩
          ...

      inductive GlobalName where
        | X

      instance : Aeneas.Deep.GlobalNames GlobalName TypeName where
        defs
          | GlobalName.X => ⟨(.scalar (.u .U32)), fun _ => X⟩
    ]}
    The functions (including the ones generated for loops and loop bodies, and
    the opaque ones) and the globals without trait clauses, whose signatures can
    be described, are in the closed world. The builtin functions (standard
    library models) are not. *)

let extract_closed_world (ctx : extraction_ctx) (fmt : F.formatter) : unit =
  (* The closed world *)
  let infos =
    List.filter_map
      (fun (id, (decl : type_decl)) ->
        let span = decl.item_meta.span in
        if
          type_is_tuple_like ctx (TAdt (TAdtId id, empty_generic_args))
          || decl.generics.trait_clauses <> []
        then None
        else
          let name =
            try Some (ctx_get_type (Some span) (TAdtId id) ctx)
            with Errors.CFailure _ -> None
          in
          match name with
          | None -> None
          | Some name -> (
              let keep_types =
                TypeDeclId.TreeMap.find_opt id ctx.types_filter_type_args_map
              in
              match
                List.find_opt (fun (n, _, _) -> n = name) builtin_type_refs
              with
              | Some (_, b, has_variants) when decl.builtin_info <> None ->
                  Some
                    ( id,
                      {
                        ctor_name = "";
                        ref = "(.builtin " ^ b ^ ")";
                        is_builtin = true;
                        decl;
                        has_variants;
                        keep_types;
                      } )
              | _ ->
                  let has_variants =
                    match (decl.kind, decl.builtin_info) with
                    | (Struct _ | Enum _), None -> true
                    | _ -> false
                  in
                  let ctor_name = type_name_ctor name in
                  Some
                    ( id,
                      {
                        ctor_name;
                        ref = "(.crate " ^ ctor_name ^ ")";
                        is_builtin = false;
                        decl;
                        has_variants;
                        keep_types;
                      } )))
      (TypeDeclId.Map.bindings ctx.trans_types)
  in
  closed_world := TypeDeclId.Map.of_list infos;
  let crate_infos = List.filter (fun (_, info) -> not info.is_builtin) infos in
  (* The descriptors of the fields, over the parameters of the declarations.
     The types whose fields can't be described lose their variants. *)
  let infos =
    List.map
      (fun (id, info) ->
        if not info.has_variants then (id, info, [])
        else
          let tenv = mk_deep_tyenv info.decl.generics false in
          let span = info.decl.item_meta.span in
          let variants =
            list_map_opt
              (fun fields ->
                list_map_opt
                  (fun (f : field) -> deep_ty span ctx tenv f.field_ty)
                  fields)
              (type_decl_variants_fields info.decl)
          in
          match variants with
          | Some (_ :: _ as variants) -> (id, info, variants)
          | _ ->
              (* An empty enumeration has no constructor, no eliminator entry
                 ([TypeNames.elim?] is [none]) and no instances *)
              info.has_variants <- false;
              (id, info, []))
      crate_infos
  in
  let list (l : string list) = "[" ^ String.concat ", " l ^ "]" in
  (* The enumeration *)
  F.pp_print_break fmt 0 0;
  F.pp_print_string fmt "/-- The type declarations of the crate -/";
  F.pp_print_break fmt 0 0;
  F.pp_open_vbox fmt ctx.indent_incr;
  F.pp_print_string fmt ("inductive " ^ type_name_enum ^ " where");
  List.iter
    (fun (_, info, _) ->
      F.pp_print_cut fmt ();
      F.pp_print_string fmt
        ("| "
        ^ String.sub info.ctor_name
            (String.length type_name_enum + 1)
            (String.length info.ctor_name - String.length type_name_enum - 1)))
    infos;
  (* The C printer needs the names of the constructors, the L compiler compares
     descriptors *)
  F.pp_print_cut fmt ();
  F.pp_print_string fmt "deriving Repr, DecidableEq";
  F.pp_close_box fmt ();
  F.pp_print_break fmt 0 0;
  (* The descriptors of the external types without parameters, read from their
     Lean models (see {!type_has_model_ty}) *)
  List.iter
    (fun (id, info, _) ->
      if type_has_model_ty info then (
        let span = info.decl.item_meta.span in
        let name = ctx_get_type (Some span) (TAdtId id) ctx in
        F.pp_print_break fmt 0 0;
        F.pp_print_string fmt
          ("/-- The descriptor of the external type `" ^ name
         ^ "`: that of its Lean model when the model is a definition of a \
            described type, the opaque type otherwise -/");
        F.pp_print_break fmt 0 0;
        F.pp_open_hovbox fmt ctx.indent_incr;
        F.pp_print_string fmt
          ("@[reducible] def " ^ info.ctor_name ^ ".ty : " ^ deep_prefix
         ^ "Ty " ^ type_name_enum ^ " :=");
        F.pp_print_space fmt ();
        F.pp_print_string fmt
          ("deep_model_ty% " ^ name ^ " (.adt " ^ info.ref ^ " [] [])");
        F.pp_close_box fmt ();
        F.pp_print_break fmt 0 0))
    infos;
  (* The [TypeNames] instance *)
  F.pp_print_break fmt 0 0;
  F.pp_open_vbox fmt ctx.indent_incr;
  F.pp_print_string fmt
    ("instance : " ^ deep_prefix ^ "TypeNames " ^ type_name_enum ^ " where");
  F.pp_print_cut fmt ();
  if infos = [] then (
    F.pp_print_string fmt "denote t _ := nomatch t";
    F.pp_print_cut fmt ();
    F.pp_print_string fmt "variants t := nomatch t";
    F.pp_print_cut fmt ();
    F.pp_print_string fmt "elim? t _ := nomatch t")
  else (
    F.pp_open_vbox fmt ctx.indent_incr;
    F.pp_print_string fmt "denote";
    List.iter
      (fun (id, info, _) ->
        let span = info.decl.item_meta.span in
        let name = ctx_get_type (Some span) (TAdtId id) ctx in
        let types = filter_type_args info.keep_types info.decl.generics.types in
        let num_cgs = List.length info.decl.generics.const_generics in
        F.pp_print_cut fmt ();
        F.pp_open_hovbox fmt ctx.indent_incr;
        F.pp_print_string fmt
          ("| " ^ info.ctor_name ^ ", "
          ^ (if types = [] && num_cgs = 0 then "_" else "ρ")
          ^ " => " ^ name);
        List.iteri
          (fun i _ ->
            F.pp_print_space fmt ();
            F.pp_print_string fmt
              ("(" ^ deep_prefix ^ "tyAt ρ.types " ^ string_of_int i ^ ")"))
          types;
        for i = 0 to num_cgs - 1 do
          F.pp_print_space fmt ();
          F.pp_print_string fmt
            ("(ρ.consts.getD " ^ string_of_int i ^ " (Std.Usize.ofNat 0))")
        done;
        F.pp_close_box fmt ())
      infos;
    F.pp_close_box fmt ();
    F.pp_print_cut fmt ();
    F.pp_open_vbox fmt ctx.indent_incr;
    F.pp_print_string fmt "variants";
    List.iter
      (fun (id, info, variants) ->
        F.pp_print_cut fmt ();
        F.pp_open_hovbox fmt ctx.indent_incr;
        F.pp_print_string fmt ("| " ^ info.ctor_name ^ " =>");
        F.pp_print_space fmt ();
        (if type_has_model_variants info then
           let span = info.decl.item_meta.span in
           let name = ctx_get_type (Some span) (TAdtId id) ctx in
           F.pp_print_string fmt ("deep_model_variants% " ^ name)
         else F.pp_print_string fmt (list (List.map list variants)));
        F.pp_close_box fmt ())
      infos;
    F.pp_close_box fmt ();
    (* The eliminator table: the entries are the bodies of the [ElimFn]
       instances below, whose law [elim_canon] is reflexivity *)
    F.pp_print_cut fmt ();
    F.pp_open_vbox fmt ctx.indent_incr;
    F.pp_print_string fmt "elim?";
    List.iter
      (fun (id, info, _) ->
        F.pp_print_cut fmt ();
        F.pp_open_hovbox fmt ctx.indent_incr;
        let body =
          if info.has_variants && not info.is_builtin then
            let span = info.decl.item_meta.span in
            let name = ctx_get_type (Some span) (TAdtId id) ctx in
            "some (" ^ elim_body name info.decl ^ ")"
          else if type_has_model_variants info then
            let span = info.decl.item_meta.span in
            "deep_model_elim% " ^ ctx_get_type (Some span) (TAdtId id) ctx
          else "none"
        in
        F.pp_print_string fmt ("| " ^ info.ctor_name ^ ", _ => " ^ body);
        F.pp_close_box fmt ())
      infos;
    F.pp_close_box fmt ());
  F.pp_close_box fmt ();
  F.pp_print_break fmt 0 0;
  (* The instances *)
  List.iter
    (fun (id, info, _) ->
      if type_has_model_variants info then (
        (* The instances of an external type, from its Lean model *)
        let span = info.decl.item_meta.span in
        let name = ctx_get_type (Some span) (TAdtId id) ctx in
        F.pp_print_break fmt 0 0;
        F.pp_print_string fmt
          ("deep_model_instances% " ^ type_name_enum ^ " " ^ info.ref ^ " "
         ^ name))
      else if info.has_variants && not info.is_builtin then (
        let span = info.decl.item_meta.span in
        let name = ctx_get_type (Some span) (TAdtId id) ctx in
        let variants = type_decl_variants_fields info.decl in
        (* [ElimFn] has a law with a default proof: the instance must be a
           structure instance for the default to apply *)
        let print_instance ?(field : string option) (cls : string)
            (args : string) (body : string) =
          F.pp_print_break fmt 0 0;
          F.pp_open_hovbox fmt ctx.indent_incr;
          F.pp_print_string fmt
            ("instance : " ^ deep_prefix ^ cls ^ " " ^ type_name_enum ^ " "
           ^ info.ref ^ args ^ " :=");
          F.pp_print_space fmt ();
          (match field with
          | None -> F.pp_print_string fmt ("⟨fun _ => " ^ body ^ "⟩")
          | Some f ->
              F.pp_print_string fmt ("{ " ^ f ^ " := fun _ => " ^ body ^ " }"));
          F.pp_close_box fmt ()
        in
        (* Eliminator *)
        print_instance ~field:"elim" "ElimFn" "" (elim_body name info.decl);
        (* Constructors *)
        List.iteri
          (fun vid (fields : field list) ->
            let cons =
              match info.decl.kind with
              | Enum _ ->
                  ctx_get_variant span (TAdtId id) (VariantId.of_int vid) ctx
              | _ -> ctx_get_struct span (TAdtId id) ctx
            in
            let args = List.mapi (fun i _ -> "a" ^ string_of_int i) fields in
            let body =
              if args = [] then cons
              else
                "fun " ^ String.concat " " args ^ " => " ^ cons ^ " "
                ^ String.concat " " args
            in
            print_instance ~field:"ctor" "CtorFn" (" " ^ string_of_int vid) body)
          variants;
        (* Projectors *)
        match info.decl.kind with
        | Struct fields ->
            List.iteri
              (fun i _ ->
                let field =
                  ctx_get_field span (TAdtId id) (FieldId.of_int i) ctx
                in
                print_instance ~field:"proj" "ProjFn"
                  (" " ^ string_of_int i)
                  ("fun x => x." ^ field))
              fields
        | _ -> ()))
    infos;
  F.pp_print_break fmt 0 0;
  (*
   * The functions
   *)
  Hashtbl.reset fun_world;
  let funs =
    List.concat_map
      (fun (id, (trans : TranslateCore.fun_and_loops)) ->
        (trans.f, None)
        :: List.mapi
             (fun i (f : fun_decl) -> (f, Some (LoopId.of_int i, false)))
             trans.loops
        @ List.mapi
            (fun i (f : fun_decl) -> (f, Some (LoopId.of_int i, true)))
            trans.bodies
        |> List.filter_map (fun ((decl : fun_decl), lp) ->
            let span = decl.item_meta.span in
            (* The builtin functions the library describes *)
            let prim =
              match decl.builtin_info with
              | Some bi -> List.assoc_opt bi.extract_name prim_table
              | None -> None
            in
            (* The Lean models of the primitives don't take the trait
               instances of the Rust signature (e.g. [Clone] for
               [core::array::repeat]) *)
            if
              (decl.builtin_info <> None && prim = None)
              || decl.is_global_decl_body
              || (prim = None && decl.signature.generics.trait_clauses <> [])
            then None
            else
              let name =
                match prim with
                | Some _ -> Some ""
                | None -> (
                    try Some (ctx_get_local_function span id lp ctx)
                    with Errors.CFailure _ -> None)
              in
              let tenv = mk_deep_tyenv decl.signature.generics false in
              match
                ( name,
                  list_map_opt (deep_ty span ctx tenv) decl.signature.inputs,
                  deep_ty span ctx tenv decl.signature.output )
              with
              | Some name, Some inputs, Some output ->
                  let fun_ctor, fun_ref =
                    match prim with
                    | Some p -> ("", "(.prim " ^ p ^ ")")
                    | None ->
                        let c = name_ctor fun_name_enum name in
                        (c, "(.crate " ^ c ^ ")")
                  in
                  let info =
                    {
                      fun_ctor;
                      fun_ref;
                      is_prim = prim <> None;
                      prim_impl =
                        (match decl.builtin_info with
                        | Some bi ->
                            List.assoc_opt bi.extract_name prim_required_impl
                        | None -> None);
                      keep_fun_types =
                        FunDeclId.TreeMap.find_opt id
                          ctx.funs_filter_type_args_map;
                      fun_decl = decl;
                      loop = lp;
                    }
                  in
                  Hashtbl.add fun_world (fun_world_key id lp) info;
                  if prim <> None then None
                  else Some (name, info, inputs, output)
              | _ -> None))
      (FunDeclId.Map.bindings ctx.trans_funs)
  in
  (* The instances: the calls, in the bodies of the crate, to functions with
     trait clauses (not in the closed world above) at closed types and trait
     instances, when the signature at these arguments can be described: opaque
     functions, and the functions of the crate (transitively, from the bodies of
     their instances) *)
  Hashtbl.reset fun_instances;
  fun_instances_order := [];
  let closed_tenv = mk_deep_tyenv empty_generic_params false in
  (* A builtin which takes a closure (a clause on [Fn], [FnMut] or [FnOnce]):
     its Lean model is a combinator ([core.array.from_fn] fills the array in a
     state monad), which [deep_unfold%] does not unfold to code. Its instances
     are functions of the closed world, as those of the functions without a
     body, which a model can define. The other builtins are not: their Lean
     models are unfolded, or they are leaves. *)
  let takes_closure (decl : fun_decl) : bool =
    List.exists
      (fun (tp : trait_param) ->
        match TraitDeclId.Map.find_opt tp.trait_id ctx.trans_trait_decls with
        | Some d ->
            List.mem
              (name_to_string ctx d.item_meta.name)
              [
                "core::ops::function::Fn";
                "core::ops::function::FnMut";
                "core::ops::function::FnOnce";
              ]
        | None -> false)
      decl.signature.generics.trait_clauses
  in
  (* The calls of a body to functions with trait clauses at closed instances:
     their instances, transitively (the instances of the functions of the crate
     have a body, which calls other instances) *)
  let rec register_calls (span : Meta.span) (e : texpr) : unit =
    let visitor =
      object
        inherit [_] iter_expr as super

        method! visit_Qualif env q =
          (match q.id with
          | FunOrOp (Fun (FromLlbc (FunId fid, lp))) ->
              register_instance span fid lp q.generics
          | _ -> ());
          super#visit_Qualif env q
      end
    in
    visitor#visit_texpr () e
  and register_instance (span : Meta.span) (fid : FunDeclId.id)
      (lp : (LoopId.id * bool) option) (generics : generic_args) : unit =
    match fun_decl_of_loop ctx fid lp with
    | Some decl
      when decl.signature.generics.trait_clauses <> []
           && closed_fun_info fid lp = None
           && (decl.body = None
               && (decl.builtin_info = None || takes_closure decl)
               (* A function of the crate: its body at the arguments *)
               || (decl.body <> None && decl.builtin_info = None)) -> (
        match fun_instance_names span ctx fid lp generics with
        | Some (ctor, name) when not (Hashtbl.mem fun_instances ctor) -> (
            let subst =
              make_subst_from_generics decl.signature.generics generics
            in
            let isig = fun_sig_substitute subst decl.signature in
            match
              ( list_map_opt (deep_ty span ctx closed_tenv) isig.inputs,
                deep_ty span ctx closed_tenv isig.output )
            with
            | Some _, Some _ ->
                let body = instance_body ctx decl generics in
                let inst =
                  {
                    inst_ctor = ctor;
                    inst_name = name;
                    inst_fid = fid;
                    inst_lp = lp;
                    inst_generics = generics;
                    inst_inputs = isig.inputs;
                    inst_output = isig.output;
                    inst_body = body;
                  }
                in
                Hashtbl.add fun_instances ctor inst;
                fun_instances_order := !fun_instances_order @ [ inst ];
                Option.iter
                  (fun (b : fun_body) ->
                    register_calls decl.item_meta.span b.body)
                  body
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  List.iter
    (fun (_, (trans : TranslateCore.fun_and_loops)) ->
      List.iter
        (fun (decl : fun_decl) ->
          match decl.body with
          | None -> ()
          | Some body -> register_calls decl.item_meta.span body.body)
        ((trans.f :: trans.loops) @ trans.bodies))
    (FunDeclId.Map.bindings ctx.trans_funs);
  (* The interpretation of the parameters of a declaration, as arguments:
     [(Aeneas.Deep.tyAt ρ.types 0) ... (ρ.consts.getD 0 (Std.Usize.ofNat 0))] *)
  let print_params (generics : generic_params) : unit =
    List.iteri
      (fun i _ ->
        F.pp_print_space fmt ();
        F.pp_print_string fmt
          ("(" ^ deep_prefix ^ "tyAt ρ.types " ^ string_of_int i ^ ")"))
      generics.types;
    List.iteri
      (fun i _ ->
        F.pp_print_space fmt ();
        F.pp_print_string fmt
          ("(ρ.consts.getD " ^ string_of_int i ^ " (Std.Usize.ofNat 0))"))
      generics.const_generics
  in
  let has_params (generics : generic_params) : bool =
    generics.types <> [] || generics.const_generics <> []
  in
  let strip (enum : string) (ctor : string) : string =
    String.sub ctor
      (String.length enum + 1)
      (String.length ctor - String.length enum - 1)
  in
  F.pp_print_break fmt 0 0;
  F.pp_print_string fmt "/-- The functions of the crate -/";
  F.pp_print_break fmt 0 0;
  F.pp_open_vbox fmt ctx.indent_incr;
  F.pp_print_string fmt ("inductive " ^ fun_name_enum ^ " where");
  List.iter
    (fun (_, info, _, _) ->
      F.pp_print_cut fmt ();
      F.pp_print_string fmt ("| " ^ strip fun_name_enum info.fun_ctor))
    funs;
  List.iter
    (fun (inst : fun_instance) ->
      F.pp_print_cut fmt ();
      F.pp_print_string fmt ("| " ^ strip fun_name_enum inst.inst_ctor))
    !fun_instances_order;
  F.pp_print_cut fmt ();
  F.pp_print_string fmt "deriving Repr";
  F.pp_close_box fmt ();
  F.pp_print_break fmt 0 0;
  F.pp_print_break fmt 0 0;
  F.pp_open_vbox fmt ctx.indent_incr;
  F.pp_print_string fmt
    ("instance : " ^ deep_prefix ^ "FunNames " ^ fun_name_enum ^ " "
   ^ type_name_enum ^ " where");
  F.pp_print_cut fmt ();
  (* The implementation at the interpretation [ρ] of the parameters:
     [fun ρ => @NAME (ρ.types.getD 0 Unit) ...] *)
  let print_impl (name : string) (generics : generic_params) : unit =
    F.pp_open_hovbox fmt ctx.indent_incr;
    F.pp_print_string fmt
      ("fun "
      ^ (if has_params generics then "ρ" else "_")
      ^ " => "
      ^ (if has_params generics then "@" else "")
      ^ name);
    print_params generics;
    F.pp_close_box fmt ()
  in
  if funs = [] && !fun_instances_order = [] then
    F.pp_print_string fmt "defs f := nomatch f"
  else (
    F.pp_open_vbox fmt ctx.indent_incr;
    F.pp_print_string fmt "defs";
    List.iter
      (fun (name, info, inputs, output) ->
        F.pp_print_cut fmt ();
        F.pp_open_hovbox fmt ctx.indent_incr;
        F.pp_print_string fmt ("| " ^ info.fun_ctor ^ " =>");
        F.pp_print_space fmt ();
        F.pp_print_string fmt ("⟨⟨" ^ list inputs ^ ",");
        F.pp_print_space fmt ();
        F.pp_print_string fmt (output ^ "⟩,");
        F.pp_print_space fmt ();
        print_impl name info.fun_decl.signature.generics;
        F.pp_print_string fmt "⟩";
        F.pp_close_box fmt ())
      funs;
    (* The instances: the function at its arguments, eta-expanded with the
       types of the signature *)
    List.iter
      (fun (inst : fun_instance) ->
        let decl =
          [%silent_unwrap_opt_span] None
            (fun_decl_of_loop ctx inst.inst_fid inst.inst_lp)
        in
        let span = decl.item_meta.span in
        let _, fresh = FVarId.fresh_stateful_generator () in
        let vars =
          List.map
            (fun ty -> { id = fresh (); basename = None; ty })
            inst.inst_inputs
        in
        let ctx', names = ctx_add_vars span vars ctx in
        let head =
          {
            e =
              Qualif
                {
                  id =
                    FunOrOp
                      (Fun (FromLlbc (FunId inst.inst_fid, inst.inst_lp)));
                  generics = inst.inst_generics;
                };
            ty = mk_arrows inst.inst_inputs inst.inst_output;
          }
        in
        let shallow =
          [%add_loc] mk_apps span head (List.map mk_texpr_from_fvar vars)
        in
        let shallow = { shallow with ty = inst.inst_output } in
        F.pp_print_cut fmt ();
        F.pp_open_hovbox fmt ctx.indent_incr;
        F.pp_print_string fmt ("| " ^ inst.inst_ctor ^ " =>");
        F.pp_print_space fmt ();
        F.pp_print_string fmt
          ("⟨⟨"
          ^ list (List.map (deep_ty_def span ctx closed_tenv) inst.inst_inputs)
          ^ ",");
        F.pp_print_space fmt ();
        F.pp_print_string fmt
          (deep_ty_def span ctx closed_tenv inst.inst_output ^ "⟩,");
        F.pp_print_space fmt ();
        F.pp_open_hovbox fmt ctx.indent_incr;
        F.pp_print_string fmt "fun _ =>";
        if vars <> [] then (
          F.pp_print_space fmt ();
          F.pp_print_string fmt "fun";
          List.iter2
            (fun name (v : fvar) ->
              F.pp_print_space fmt ();
              F.pp_print_string fmt ("(" ^ name ^ " : ");
              extract_ty span ctx' fmt TypeDeclId.TreeSet.empty ~inside:false
                v.ty;
              F.pp_print_string fmt ")")
            names vars;
          F.pp_print_space fmt ();
          F.pp_print_string fmt "=>");
        F.pp_print_space fmt ();
        F.pp_open_hovbox fmt ctx.indent_incr;
        F.pp_print_string fmt "(";
        extract_texpr span ctx' fmt ~inside:false ~inside_do:false shallow;
        F.pp_print_space fmt ();
        F.pp_print_string fmt ":";
        F.pp_print_space fmt ();
        extract_ty span ctx' fmt TypeDeclId.TreeSet.empty ~inside:false
          shallow.ty;
        F.pp_print_string fmt ")";
        F.pp_close_box fmt ();
        F.pp_close_box fmt ();
        F.pp_print_string fmt "⟩";
        F.pp_close_box fmt ())
      !fun_instances_order;
    F.pp_close_box fmt ());
  F.pp_close_box fmt ();
  F.pp_print_break fmt 0 0;
  (*
   * The globals
   *)
  let globals =
    List.filter_map
      (fun (id, (global : global_decl)) ->
        let span = global.span in
        (* The anonymous (promoted) constants are not extracted: their reads
           are inlined (see [Translate.export_global]) *)
        let is_anon_const =
          match
            Charon.GAstUtils.GlobalDecls.find_opt id
              ctx.trans_ctx.crate.global_decls
          with
          | Some g -> LlbcAstUtils.global_decl_is_anon_const g
          | None -> false
        in
        if
          global.builtin_info <> None
          || global.generics.trait_clauses <> []
          || is_anon_const
        then None
        else
          let name =
            try Some (ctx_get_global span id ctx)
            with Errors.CFailure _ -> None
          in
          let tenv = mk_deep_tyenv global.generics false in
          match (name, deep_ty span ctx tenv global.ty) with
          | Some name, Some ty ->
              Some
                ( name,
                  { global_ctor = name_ctor global_name_enum name; global },
                  ty )
          | _ -> None)
      (GlobalDeclId.Map.bindings ctx.trans_globals)
  in
  global_world :=
    GlobalDeclId.Map.of_list
      (List.map (fun (_, info, _) -> (info.global.def_id, info)) globals);
  F.pp_print_break fmt 0 0;
  F.pp_print_string fmt "/-- The globals of the crate -/";
  F.pp_print_break fmt 0 0;
  F.pp_open_vbox fmt ctx.indent_incr;
  F.pp_print_string fmt ("inductive " ^ global_name_enum ^ " where");
  List.iter
    (fun (_, info, _) ->
      F.pp_print_cut fmt ();
      F.pp_print_string fmt ("| " ^ strip global_name_enum info.global_ctor))
    globals;
  F.pp_print_cut fmt ();
  F.pp_print_string fmt "deriving Repr";
  F.pp_close_box fmt ();
  F.pp_print_break fmt 0 0;
  F.pp_print_break fmt 0 0;
  F.pp_open_vbox fmt ctx.indent_incr;
  F.pp_print_string fmt
    ("instance : " ^ deep_prefix ^ "GlobalNames " ^ global_name_enum ^ " "
   ^ type_name_enum ^ " where");
  F.pp_print_cut fmt ();
  if globals = [] then F.pp_print_string fmt "defs g := nomatch g"
  else (
    F.pp_open_vbox fmt ctx.indent_incr;
    F.pp_print_string fmt "defs";
    List.iter
      (fun (name, info, ty) ->
        F.pp_print_cut fmt ();
        F.pp_open_hovbox fmt ctx.indent_incr;
        F.pp_print_string fmt ("| " ^ info.global_ctor ^ " =>");
        F.pp_print_space fmt ();
        F.pp_print_string fmt ("⟨" ^ ty ^ ",");
        F.pp_print_space fmt ();
        print_impl name info.global.generics;
        F.pp_print_string fmt "⟩";
        F.pp_close_box fmt ())
      globals;
    F.pp_close_box fmt ());
  F.pp_close_box fmt ();
  F.pp_print_break fmt 0 0

(** {1 Patterns and leaves} *)

(** Translate a pattern to a deep pattern, if supported.

    Returns the list of the variables bound by the pattern, in binding order
    (which is the order of the environment extension), together with a printer
    for the deep pattern. *)
let rec deep_pat (span : Meta.span) (ctx : extraction_ctx) (p : tpat) :
    (fvar list * (F.formatter -> unit)) option =
  match p.pat with
  | POpen (v, _) -> Some ([ v ], fun fmt -> F.pp_print_string fmt ".var")
  | PIgnored -> Some ([], fun fmt -> F.pp_print_string fmt ".ignore")
  | PAdt { variant_id = None; fields } when type_is_tuple_like ctx p.ty -> (
      match fields with
      | [] -> Some ([], fun fmt -> F.pp_print_string fmt ".ignore")
      | [ f ] -> deep_pat span ctx f
      | _ -> (
          match list_map_opt (deep_pat span ctx) fields with
          | None -> None
          | Some pats ->
              Some
                ( List.concat_map fst pats,
                  fun fmt ->
                    F.pp_print_string fmt "(.tuple ";
                    List.iter
                      (fun (_, p) ->
                        F.pp_print_string fmt "(.cons ";
                        p fmt;
                        F.pp_print_space fmt ())
                      pats;
                    F.pp_print_string fmt ".nil";
                    List.iter (fun _ -> F.pp_print_string fmt ")") pats;
                    F.pp_print_string fmt ")" )))
  | PConstant _ | PBound _ | PAdt _ -> None

(** Bind the variables of a pattern: add them to the extraction context (to
    generate their names) and to the deep environment. *)
let bind_vars (span : Meta.span) (ctx : extraction_ctx) (env : denv)
    (vs : fvar list) : extraction_ctx * denv =
  let ctx, _ = ctx_add_vars span vs ctx in
  (ctx, List.map (fun (v : fvar) -> v.id) vs @ env)

(** Print a shallow expression with a type annotation: [(e : ty)] *)
let extract_annotated_shallow (span : Meta.span) (ctx : extraction_ctx)
    (fmt : F.formatter) (e : texpr) : unit =
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt "(";
  extract_texpr span ctx fmt ~inside:false ~inside_do:false e;
  F.pp_print_space fmt ();
  F.pp_print_string fmt ":";
  F.pp_print_space fmt ();
  extract_ty span ctx fmt TypeDeclId.TreeSet.empty ~inside:false e.ty;
  F.pp_print_string fmt ")";
  F.pp_close_box fmt ()

(** The tag of a leaf standing for a qualifier *)
let qualif_tag (ctx : extraction_ctx) (q : qualif) : string =
  let quoted (s : string) = lean_string_literal s in
  match q.id with
  | FunOrOp (Fun fid) ->
      "(.fn " ^ quoted (fun_or_op_id_to_string ctx (Fun fid)) ^ ")"
  | FunOrOp (Unop unop) ->
      "(.unop " ^ quoted (fun_or_op_id_to_string ctx (Unop unop)) ^ ")"
  | FunOrOp (Binop binop) ->
      "(.binop " ^ quoted (binop_to_string ctx binop) ^ ")"
  | Global gid -> "(.global " ^ quoted (global_decl_id_to_string ctx gid) ^ ")"
  | AdtCons cons ->
      let name =
        match cons.variant_id with
        | Some _ -> adt_variant_to_string None ctx cons.adt_id cons.variant_id
        | None -> type_id_to_string ctx cons.adt_id
      in
      "(.ctor " ^ quoted name ^ ")"
  | Proj proj ->
      "(.proj "
      ^ quoted (adt_field_to_string None ctx proj.adt_id proj.field_id)
      ^ ")"
  | ScalarValProj _ -> "(.proj \"val\")"
  | TraitConst _ -> "(.other \"trait_const\")"
  | MkDynTrait _ -> "(.other \"dyn\")"
  | LoopOp -> "(.other \"loop\")"

(** Print the escape hatch: the whole expression is printed shallowly, as a
    function of the environment.

    We bind the variables of the environment with let-bindings rather than with
    a pattern-matching lambda ([fun | x ::ₑ y ::ₑ .nil => ...]): pattern
    matching on long environments makes Lean generate matchers which the kernel
    rejects (observed with 14 variables). The name of the environment is quoted
    so that it can't clash with a variable name coming from Rust.
    {[
      (.shallow TY (fun «deep env» =>
        let x := Aeneas.Deep.Var.get .zero «deep env»
        let y := Aeneas.Deep.Var.get (.succ .zero) «deep env»
        (BODY : T)))
    ]}
    [ty] is the type of the expression (the expected type when it is known). *)
let extract_deep_escape (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (env : denv) (fmt : F.formatter) (ty : ty) (e : texpr) :
    unit =
  let env_name = "«deep env»" in
  F.pp_open_vbox fmt ctx.indent_incr;
  F.pp_print_string fmt
    ("(.shallow " ^ deep_ty_def span ctx tenv ty ^ " (fun " ^ env_name ^ " =>");
  List.iteri
    (fun i id ->
      F.pp_print_cut fmt ();
      F.pp_print_string fmt
        ("let " ^ ctx_get_var span id ctx ^ " := " ^ deep_prefix ^ "Var.get ");
      extract_var_index fmt i;
      F.pp_print_string fmt (" " ^ env_name))
    env;
  F.pp_print_cut fmt ();
  (* The body is annotated with its shallow type: the expected type coming
     from the node is the (reducible) denotation of a descriptor, which the
     tactics of the auto-parameters of the shallow code (array literals, ...)
     don't see through *)
  extract_annotated_shallow span ctx fmt { e with ty };
  F.pp_print_string fmt "))";
  F.pp_close_box fmt ()

(** The deep node for a binary operation, if there is one: the constructor and
    its data, to be applied to the two deep arguments. *)
let deep_binop (binop : binop) : string option =
  match binop with
  | Add (OPanic, ty) -> Some (".scalarBinop .add " ^ scalar_ty_str ty)
  | Sub (OPanic, ty) -> Some (".scalarBinop .sub " ^ scalar_ty_str ty)
  | Mul (OPanic, ty) -> Some (".scalarBinop .mul " ^ scalar_ty_str ty)
  | Div (OPanic, ty) -> Some (".scalarBinop .div " ^ scalar_ty_str ty)
  | Rem (OPanic, ty) -> Some (".scalarBinop .rem " ^ scalar_ty_str ty)
  | Shl (OPanic, ty, rhs) ->
      Some (".scalarBinop (.shl " ^ scalar_ty_str rhs ^ ") " ^ scalar_ty_str ty)
  | Shr (OPanic, ty, rhs) ->
      Some (".scalarBinop (.shr " ^ scalar_ty_str rhs ^ ") " ^ scalar_ty_str ty)
  | BitAnd ty -> Some (".scalarBitop .and " ^ scalar_ty_str ty)
  | BitOr ty -> Some (".scalarBitop .or " ^ scalar_ty_str ty)
  | BitXor ty -> Some (".scalarBitop .xor " ^ scalar_ty_str ty)
  (* The wrapping arithmetic: pure operations, as the bitwise ones *)
  | Add (OWrap, ty) -> Some (".scalarBitop .wadd " ^ scalar_ty_str ty)
  | Sub (OWrap, ty) -> Some (".scalarBitop .wsub " ^ scalar_ty_str ty)
  | Mul (OWrap, ty) -> Some (".scalarBitop .wmul " ^ scalar_ty_str ty)
  | BoolAnd -> Some ".boolBinop .and"
  | BoolOr -> Some ".boolBinop .or"
  | BoolXor -> Some ".boolBinop .xor"
  | Ne _ -> Some ".bne"
  | _ -> None

(** The deep node for a unary operation, if there is one *)
let deep_unop (unop : unop) : string option =
  match unop with
  | Neg ty when Scalars.integer_type_is_signed ty ->
      Some (".neg ." ^ int_name ty)
  | Not (Some ty) -> Some (".bitNot " ^ scalar_ty_str ty)
  | Not None -> Some ".boolNot"
  | Cast (CastLit (src, tgt))
    when literal_type_is_integer src && literal_type_is_integer tgt ->
      let src = literal_as_integer src in
      let tgt = literal_as_integer tgt in
      Some (".cast " ^ scalar_ty_str src ^ " " ^ scalar_ty_str tgt)
  | Cast (CastLit (TBool, tgt)) when literal_type_is_integer tgt ->
      Some (".castFromBool " ^ scalar_ty_str (literal_as_integer tgt))
  | _ -> None

(** Print a literal as a deep node, if there is one ([.uscalarLit], ...).

    The bound of a scalar literal is discharged with [decide]: the bounds
    ([UScalar.cMax], ...) are concrete numbers for all the scalar types, the
    platform-dependent ones being approximated conservatively. *)
let extract_deep_literal (fmt : F.formatter) (lit : literal) : bool =
  match lit with
  | VScalar sv ->
      let ty = Scalars.get_ty sv in
      let v = Scalars.get_val sv in
      let cons =
        if Scalars.integer_type_is_signed ty then ".iscalarLit"
        else ".uscalarLit"
      in
      let v =
        if Z.lt v Z.zero then "(" ^ Z.to_string v ^ ")" else Z.to_string v
      in
      F.pp_print_string fmt
        ("(" ^ cons ^ " ." ^ int_name ty ^ " " ^ v ^ " (by decide))");
      true
  | VBool b ->
      F.pp_print_string fmt
        ("(.boolLit " ^ (if b then "true" else "false") ^ ")");
      true
  | _ -> false

(** Is the expression the [Result.ok] constructor (as a qualifier or as a pure
    builtin)? *)
let is_result_ok (app : texpr) : bool =
  match app.e with
  | Qualif { id = FunOrOp (Fun (Pure Return)); _ } -> true
  | Qualif
      { id = AdtCons { adt_id = TBuiltin TResult; variant_id = Some vid }; _ }
    -> vid = result_ok_id
  | _ -> false

(** Is the expression the [Result.fail] constructor? *)
let is_result_fail (app : texpr) : bool =
  match app.e with
  | Qualif { id = FunOrOp (Fun (Pure Fail)); _ } -> true
  | Qualif
      { id = AdtCons { adt_id = TBuiltin TResult; variant_id = Some vid }; _ }
    -> vid = result_fail_id
  | _ -> false

(** The type [ty] such that the given type is [Result ty], if any *)
let unwrap_result_ty (ty : ty) : ty option =
  match ty with
  | TAdt (TBuiltin TResult, { types = [ ty ]; _ }) -> Some ty
  | _ -> None

(** {1 Matches} *)

(** An ADT of the closed world with variants, at some type arguments: we can
    match on it and construct it with the first-order nodes *)
type deep_adt_info = { info : closed_type_info; generics : generic_args }

(** Lookup the closed-world information for an ADT type, if it has variants *)
let deep_adt_info (ty : ty) : deep_adt_info option =
  match ty with
  | TAdt (TAdtId id, generics) -> (
      match closed_type_info id with
      | Some info when info.has_variants -> Some { info; generics }
      | _ -> None)
  | _ -> None

let type_decl_num_variants (decl : type_decl) : int =
  match decl.kind with
  | Enum variants -> List.length variants
  | Struct _ -> 1
  | Opaque -> 0

(** Plan a deep match: check that all the branches are supported, and compute,
    for every variant of the scrutinee's type, the variables bound by the branch
    and its body.

    Returns [None] if the match can't be printed with a deep eliminator (we then
    use the escape hatch). This is the case for:
    - matches on types outside the closed world (or without variants)
    - matches with a default branch ([_ => ...]): Lean compiles those to an
      auxiliary definition which is not definitionally equal to a [casesOn]
    - matches on literals, nested patterns *)
let plan_deep_match (span : Meta.span) (fresh : unit -> fvar_id) (scrut : texpr)
    (branches : match_branch list) :
    (deep_adt_info * (fvar list * texpr) list) option =
  match deep_adt_info scrut.ty with
  | None -> None
  | Some info ->
      let num_variants = type_decl_num_variants info.info.decl in
      let brs = Array.make num_variants None in
      let supported = ref true in
      List.iter
        (fun (br : match_branch) ->
          match br.pat.pat with
          | PAdt { variant_id; fields } ->
              let vid =
                match variant_id with
                | Some vid -> VariantId.to_int vid
                | None -> 0
              in
              let fields =
                List.map (tpat_replace_ignored_vars_with_free_vars fresh) fields
              in
              if
                vid < num_variants
                && List.for_all is_pat_open fields
                && Option.is_none brs.(vid)
              then
                brs.(vid) <-
                  Some
                    ( List.map
                        (fun f -> fst ([%add_loc] as_pat_open span f))
                        fields,
                      br.branch )
              else supported := false
          | PConstant _ | PBound _ | POpen _ | PIgnored -> supported := false)
        branches;
      if !supported && Array.for_all Option.is_some brs then
        Some (info, List.map Option.get (Array.to_list brs))
      else None

(** Plan a match on the value of an unsigned scalar
    ([match x.val with | n => .. | _ => ..], what the translation makes of a
    match on a [usize], {!PureMicroPassesGeneral.update_match_over_isize_usize}):
    the scalar, its type, the literal branches in order, and the default branch
*)
let plan_deep_match_val (scrut : texpr) (branches : match_branch list) :
    (texpr * integer_type * (Z.t * texpr) list * texpr) option =
  match destruct_apps scrut with
  | { e = Qualif { id = ScalarValProj ty; _ }; _ }, [ x ]
    when not (Scalars.integer_type_is_signed ty) ->
      let rec go acc (brs : match_branch list) =
        match brs with
        | [ { pat = { pat = PIgnored; _ }; branch } ] ->
            if acc = [] then None else Some (x, ty, List.rev acc, branch)
        | { pat = { pat = PConstant (VPureNat n); _ }; branch } :: rest ->
            go ((n, branch) :: acc) rest
        | _ -> None
      in
      go [] branches
  | _ -> None

(** Plan a struct pattern (a single-variant ADT pattern binding the fields of a
    structure): returns the closed-world information and the variables bound by
    the fields. *)
let plan_deep_struct_pat (span : Meta.span) (ctx : extraction_ctx)
    (fresh : unit -> fvar_id) (pat : tpat) : (deep_adt_info * fvar list) option
    =
  match pat.pat with
  | PAdt { variant_id; fields } when not (type_is_tuple_like ctx pat.ty) -> (
      (* Structures, but also enumerations with a single variant: the shallow
         printer prints [let ⟨ x, y ⟩ := e] for both, and the elaboration is
         the same ([casesOn]) *)
      match deep_adt_info pat.ty with
      | Some info
        when type_decl_num_variants info.info.decl = 1
             && Option.fold ~none:true
                  ~some:(fun vid -> VariantId.to_int vid = 0)
                  variant_id ->
          let fields =
            List.map (tpat_replace_ignored_vars_with_free_vars fresh) fields
          in
          if List.for_all is_pat_open fields then
            Some
              ( info,
                List.map (fun f -> fst ([%add_loc] as_pat_open span f)) fields
              )
          else None
      | _ -> None)
  | _ -> None

(** {1 Closed terms} *)

(** Is the expression closed data: literals and constructor applications
    (including array literals and structure values) without free variables? We
    use this to choose the tag of the leaves standing for closed terms. *)
let rec is_closed_data (e : texpr) : bool =
  match e.e with
  | Const _ -> true
  | Meta (_, e) -> is_closed_data e
  | Qualif { id = AdtCons _; _ } -> true
  | App _ -> (
      let app, args = destruct_apps e in
      match app.e with
      | Qualif { id = AdtCons _; _ } -> List.for_all is_closed_data args
      | _ -> false)
  | StructUpdate { init; updates; _ } ->
      Option.fold ~none:true ~some:is_closed_data init
      && List.for_all (fun (_, v) -> is_closed_data v) updates
  | _ -> false

(** The number of nodes of an expression *)
let rec texpr_num_nodes (e : texpr) : int =
  match e.e with
  | FVar _ | BVar _ | CVar _ | Const _ | Qualif _ | EError _ -> 1
  | Meta (_, e) -> texpr_num_nodes e
  | App (f, a) -> 1 + texpr_num_nodes f + texpr_num_nodes a
  | Lambda (_, b) -> 1 + texpr_num_nodes b
  | Let (_, _, e1, e2) -> 1 + texpr_num_nodes e1 + texpr_num_nodes e2
  | Switch (s, If (t, e)) ->
      1 + texpr_num_nodes s + texpr_num_nodes t + texpr_num_nodes e
  | Switch (s, Match brs) ->
      1 + texpr_num_nodes s
      + List.fold_left
          (fun n (br : match_branch) -> n + texpr_num_nodes br.branch)
          0 brs
  | StructUpdate { init; updates; _ } ->
      1
      + Option.fold ~none:0 ~some:texpr_num_nodes init
      + List.fold_left (fun n (_, v) -> n + texpr_num_nodes v) 0 updates
  | Loop _ -> 1

(** The number of let-bindings of an expression *)
let texpr_num_lets (e : texpr) : int =
  let count = ref 0 in
  let visitor =
    object
      inherit [_] iter_expr as super

      method! visit_Let env monadic pat e1 e2 =
        incr count;
        super#visit_Let env monadic pat e1 e2
    end
  in
  visitor#visit_texpr () e;
  !count

(** Is the expression closed (no free variables)? *)
let texpr_is_closed (e : texpr) : bool =
  FVarId.Set.subset (texpr_get_fvars e) (texpr_get_bound_fvars e)

(** Closed sub-expressions bigger than this (in number of nodes) are printed as
    a single shallow leaf rather than as a deep term: the denotation of a leaf
    is the term itself, so the theorem holds trivially, and the deep structure
    of large constant terms (precomputed tables, for instance) is of no interest
    while elaborating their deep terms is prohibitively expensive. *)
let closed_max_size = 64

(** Bodies with more than this many let-bindings are printed through the escape
    hatch: the deep term of a let-chain is quadratic in its length (every node
    carries its context), and the elaboration of chains of several hundreds of
    bindings exceeds the heartbeat budget. *)
let deep_max_lets = 500

(** The types of the pure builtins *)
let mk_usize_ty : ty = TLiteral (TUInt Usize)

let mk_array_or_slice_ty (kind : array_or_slice) (elem : ty)
    (const_generics : const_generic list) : ty =
  match kind with
  | Array ->
      TAdt
        (TBuiltin TArray, { types = [ elem ]; const_generics; trait_refs = [] })
  | Slice ->
      TAdt
        ( TBuiltin TSlice,
          { types = [ elem ]; const_generics = []; trait_refs = [] } )

(** {1 Expressions} *)

(** Print a deep expression.

    - [tenv]: the type environment of the deep term (see {!deep_tyenv})
    - [fresh]: generator of fresh variable ids, shared with the one used to open
      the binders of the function body.
    - [env]: the deep environment (see {!denv}). The extraction context [ctx]
      must contain names for all the variables of [env].
    - [expected]: the type expected by the context, when it is known (the type
      annotations of the application nodes are not always reliable after the
      micro-passes). *)
let rec extract_deep_texpr (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fresh : unit -> fvar_id) (env : denv)
    (fmt : F.formatter) ?(expected : ty option) (e : texpr) : unit =
  match e.e with
  | (App _ | Qualif _ | StructUpdate _ | Let _ | Switch _ | Lambda _)
    when texpr_num_nodes e > closed_max_size && texpr_is_closed e ->
      (* Large closed term: a single shallow leaf *)
      let ty = Option.value expected ~default:e.ty in
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt
        (if is_closed_data e then "(.lit" else "(.leaf (.other \"closed\")");
      F.pp_print_space fmt ();
      F.pp_print_string fmt (deep_ty_def span ctx tenv ty);
      F.pp_print_space fmt ();
      extract_annotated_shallow span ctx fmt { e with ty };
      F.pp_print_string fmt ")";
      F.pp_close_box fmt ()
  | FVar id -> extract_deep_var fmt (denv_index span env id)
  | BVar _ -> [%internal_error] span
  | Const lit when extract_deep_literal fmt lit -> ()
  | CVar _ | Const _ ->
      F.pp_print_string fmt ("(.lit " ^ deep_ty_def span ctx tenv e.ty ^ " ");
      extract_texpr span ctx fmt ~inside:true ~inside_do:false e;
      F.pp_print_string fmt ")"
  | Meta (_, e) -> extract_deep_texpr span ctx tenv fresh env fmt ?expected e
  | Lambda _ ->
      let xl, body = raw_destruct_lambdas e in
      extract_deep_lambdas span ctx tenv fresh env fmt ?expected e xl body
  | Let (monadic, pat, bound, next) -> (
      (* A non-monadic let-binding of a comparison binds a proposition in the
         shallow code (Lean doesn't insert a coercion to [Bool] without an
         expected type): we don't support this yet. *)
      let binds_comparison =
        (not monadic)
        &&
        match (destruct_apps bound |> fst).e with
        | Qualif { id = FunOrOp (Binop (Eq _ | Lt _ | Le _ | Gt _ | Ge _)); _ }
          -> true
        | _ -> false
      in
      let bound_ty = if monadic then mk_result_ty pat.ty else pat.ty in
      let ty = Option.value expected ~default:e.ty in
      match if binds_comparison then None else deep_pat span ctx pat with
      | None -> (
          (* Structure patterns: [let ⟨ a, b ⟩ := e] is a match with a single
             branch *)
          match
            if binds_comparison then None
            else plan_deep_struct_pat span ctx fresh pat
          with
          | None -> extract_deep_escape span ctx tenv env fmt ty e
          | Some (info, vs) ->
              if monadic then (
                (* [let ⟨ a, b ⟩ ← e; k] is elaborated to
                   [bind e (fun x => S.casesOn x (fun a b => k))] *)
                let x = { id = fresh (); basename = None; ty = pat.ty } in
                F.pp_open_hvbox fmt 0;
                F.pp_open_hovbox fmt ctx.indent_incr;
                F.pp_print_string fmt "(.bind";
                F.pp_print_space fmt ();
                extract_deep_texpr span ctx tenv fresh env fmt
                  ~expected:bound_ty bound;
                F.pp_print_space fmt ();
                F.pp_print_string fmt ".var";
                F.pp_close_box fmt ();
                F.pp_print_space fmt ();
                let ctx, env = bind_vars span ctx env [ x ] in
                extract_deep_match span ctx tenv fresh env fmt ?expected
                  (mk_texpr_from_fvar x) (Some pat.ty) info
                  [ (vs, next) ];
                F.pp_print_string fmt ")";
                F.pp_close_box fmt ())
              else
                extract_deep_match span ctx tenv fresh env fmt ?expected bound
                  (Some pat.ty) info
                  [ (vs, next) ])
      | Some (vs, ppat) ->
          F.pp_open_hvbox fmt 0;
          F.pp_open_hovbox fmt ctx.indent_incr;
          F.pp_print_string fmt (if monadic then "(.bind" else "(.let_");
          F.pp_print_space fmt ();
          (* The type of the bound expression is given by the pattern *)
          extract_deep_texpr span ctx tenv fresh env fmt ~expected:bound_ty
            bound;
          F.pp_print_space fmt ();
          ppat fmt;
          F.pp_close_box fmt ();
          F.pp_print_space fmt ();
          let ctx, env = bind_vars span ctx env vs in
          extract_deep_texpr span ctx tenv fresh env fmt ?expected next;
          F.pp_print_string fmt ")";
          F.pp_close_box fmt ())
  | Switch (scrut, If (e_then, e_else)) ->
      F.pp_open_hvbox fmt 0;
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt "(.ite";
      F.pp_print_space fmt ();
      extract_deep_cond span ctx tenv fresh env fmt scrut;
      F.pp_close_box fmt ();
      F.pp_print_space fmt ();
      extract_deep_texpr span ctx tenv fresh env fmt ?expected e_then;
      F.pp_print_space fmt ();
      extract_deep_texpr span ctx tenv fresh env fmt ?expected e_else;
      F.pp_print_string fmt ")";
      F.pp_close_box fmt ()
  | Switch (scrut, Match branches) -> (
      match plan_deep_match span fresh scrut branches with
      | Some (info, brs) ->
          extract_deep_match span ctx tenv fresh env fmt ?expected scrut None
            info brs
      | None -> (
          match plan_deep_match_val scrut branches with
          | Some (x, _, lits, default) ->
              (* A match on the value of a scalar: a [matchVal] node per
                 literal, the next one in the default branch of the previous
                 (the matcher of Lean nests its tests in the same way) *)
              let rec print lits =
                match lits with
                | [] ->
                    extract_deep_texpr span ctx tenv fresh env fmt ?expected
                      default
                | (n, br) :: rest ->
                    F.pp_open_hvbox fmt 0;
                    F.pp_open_hovbox fmt ctx.indent_incr;
                    F.pp_print_string fmt "(.matchVal";
                    F.pp_print_space fmt ();
                    extract_deep_texpr span ctx tenv fresh env fmt x;
                    F.pp_print_space fmt ();
                    F.pp_print_string fmt (Z.to_string n ^ " (by decide)");
                    F.pp_close_box fmt ();
                    F.pp_print_space fmt ();
                    extract_deep_texpr span ctx tenv fresh env fmt ?expected br;
                    F.pp_print_space fmt ();
                    print rest;
                    F.pp_print_string fmt ")";
                    F.pp_close_box fmt ()
              in
              print lits
          | None ->
              extract_deep_escape span ctx tenv env fmt
                (Option.value expected ~default:e.ty)
                e))
  | App _ | Qualif _ -> extract_deep_app span ctx tenv fresh env fmt ?expected e
  | StructUpdate { struct_id = TBuiltin TArray; init = None; updates }
    when match e.ty with
         | TAdt (TBuiltin TArray, { types = [ _ ]; _ }) -> true
         | _ -> false ->
      (* An array literal (a structure update of the builtin array type): an
         [array] node, the elements in the order of their index *)
      let elem =
        match e.ty with
        | TAdt (TBuiltin TArray, { types = [ elem ]; _ }) -> elem
        | _ -> [%internal_error] span
      in
      let values =
        List.map snd
          (List.sort (fun (f1, _) (f2, _) -> FieldId.compare_id f1 f2) updates)
      in
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt
        ("(.array "
        ^ deep_ty_def span ctx tenv elem
        ^ " "
        ^ string_of_int (List.length values)
        ^ " (by decide)");
      F.pp_print_space fmt ();
      extract_deep_exprs span ctx tenv fresh env fmt
        (List.map (fun v -> (v, elem)) values);
      F.pp_print_string fmt ")";
      F.pp_close_box fmt ()
  | StructUpdate supd -> (
      let ty = Option.value expected ~default:e.ty in
      (* A structure of the closed world with all its fields: a constructor
         node *)
      let full_ctor =
        match (supd.struct_id, supd.init, ty) with
        | TAdtId id, None, TAdt (TAdtId id', generics)
          when TypeDeclId.to_int id = TypeDeclId.to_int id' -> (
            match closed_type_info id with
            | Some info when info.has_variants -> (
                match info.decl.kind with
                | Struct fields ->
                    let updates =
                      List.sort
                        (fun (f1, _) (f2, _) -> FieldId.compare_id f1 f2)
                        supd.updates
                    in
                    if
                      List.length updates = List.length fields
                      && List.for_all Fun.id
                           (List.mapi
                              (fun i (fid, _) -> FieldId.to_int fid = i)
                              updates)
                    then Some ({ info; generics }, List.map snd updates)
                    else None
                | _ -> None)
            | _ -> None)
        | _ -> None
      in
      (* A partial update of a structure of the closed world: a constructor
         node whose other fields are projections of the initial value (what
         the elaborator makes of [{ init with f := v }]) *)
      let partial_ctor =
        match (supd.struct_id, supd.init, ty) with
        | TAdtId id, Some init, TAdt (TAdtId id', generics)
          when TypeDeclId.to_int id = TypeDeclId.to_int id' -> (
            match closed_type_info id with
            | Some info when info.has_variants -> (
                match info.decl.kind with
                | Struct _ -> Some (info, generics, init)
                | _ -> None)
            | _ -> None)
        | _ -> None
      in
      match (full_ctor, partial_ctor) with
      | Some (info, args), _ ->
          extract_deep_ctor span ctx tenv fresh env fmt info None args
      | None, Some (info, generics, init) ->
          let fields =
            type_decl_get_instantiated_fields_types info.decl None generics
          in
          F.pp_open_hovbox fmt ctx.indent_incr;
          F.pp_print_string fmt
            ("(.ctor " ^ info.ref ^ " 0 "
            ^ deep_adt_args span ctx tenv info generics
            ^ " ["
            ^ String.concat ", " (List.map (deep_ty_def span ctx tenv) fields)
            ^ "] rfl");
          F.pp_print_space fmt ();
          List.iteri
            (fun i field_ty ->
              F.pp_print_string fmt "(.cons ";
              (match List.assoc_opt (FieldId.of_int i) supd.updates with
              | Some v ->
                  extract_deep_texpr span ctx tenv fresh env fmt
                    ~expected:field_ty v
              | None ->
                  F.pp_open_hovbox fmt ctx.indent_incr;
                  F.pp_print_string fmt
                    ("(.proj " ^ info.ref ^ " " ^ string_of_int i ^ " "
                    ^ deep_adt_args span ctx tenv info generics
                    ^ " "
                    ^ deep_ty_def span ctx tenv field_ty
                    ^ " rfl");
                  F.pp_print_space fmt ();
                  extract_deep_texpr span ctx tenv fresh env fmt ~expected:ty
                    init;
                  F.pp_print_string fmt ")";
                  F.pp_close_box fmt ());
              F.pp_print_space fmt ())
            fields;
          F.pp_print_string fmt ".nil";
          List.iter (fun _ -> F.pp_print_string fmt ")") fields;
          F.pp_print_string fmt ")";
          F.pp_close_box fmt ()
      | None, None ->
          (* We eta-expand the structure update over the initial value (if
             there is one) and the field values *)
          let args =
            Option.to_list supd.init @ List.map (fun (_, v) -> v) supd.updates
          in
          let mk_shallow (args : texpr list) : texpr =
            let init, values =
              match supd.init with
              | None -> (None, args)
              | Some _ -> (
                  match args with
                  | init :: values -> (Some init, values)
                  | [] -> [%internal_error] span)
            in
            let updates =
              List.map2 (fun (fid, _) v -> (fid, v)) supd.updates values
            in
            { e with e = StructUpdate { supd with init; updates } }
          in
          let tag =
            "(.ctor "
            ^ lean_string_literal (type_id_to_string ctx supd.struct_id)
            ^ ")"
          in
          extract_deep_eta_leaf span ctx tenv fresh env fmt tag mk_shallow args
            (Some ty))
  | Loop _ ->
      (* The loop nodes should have been eliminated in {!PureMicroPasses} *)
      [%admit_raise] span "Unreachable" fmt
  | EError _ -> F.pp_print_string fmt "sorry"

(** Print a list of expressions: [(.cons A (.cons B .nil))]. The expected types
    are given with the expressions. *)
and extract_deep_exprs (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fresh : unit -> fvar_id) (env : denv)
    (fmt : F.formatter) (args : (texpr * ty) list) : unit =
  F.pp_open_hovbox fmt ctx.indent_incr;
  List.iter
    (fun (arg, expected) ->
      F.pp_print_string fmt "(.cons ";
      extract_deep_texpr span ctx tenv fresh env fmt ~expected arg;
      F.pp_print_space fmt ())
    args;
  F.pp_print_string fmt ".nil";
  List.iter (fun _ -> F.pp_print_string fmt ")") args;
  F.pp_close_box fmt ()

(** Print a call node:
    {[
      (.call FREF [targs] [cargs] [inputs] OUTPUT rfl rfl ARGS)
    ]}
    [inputs] and [output] are the signature instantiated with the arguments. *)
and extract_deep_call (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fresh : unit -> fvar_id) (env : denv)
    (fmt : F.formatter) (fref : string) (targs : ty list)
    (cargs : const_generic list) (inputs : ty list) (output : ty)
    (args : texpr list) : unit =
  extract_deep_call_gen span ctx tenv fmt fref targs cargs inputs output
    (List.map
       (fun (arg, expected) fmt ->
         extract_deep_texpr span ctx tenv fresh env fmt ~expected arg)
       (List.combine args inputs))

(** Print a call node whose arguments are printed by [args] *)
and extract_deep_call_gen (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fmt : F.formatter) (fref : string) (targs : ty list)
    (cargs : const_generic list) (inputs : ty list) (output : ty)
    (args : (F.formatter -> unit) list) : unit =
  let list (l : string list) = "[" ^ String.concat ", " l ^ "]" in
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt
    ("(.call " ^ fref ^ " "
    ^ list (List.map (deep_ty_def span ctx tenv) targs)
    ^ " "
    ^ list
        (List.map
           (fun cg ->
             [%unwrap_with_span] span (deep_cg span ctx tenv cg)
               "Could not compute the const-generic descriptor")
           cargs)
    ^ " "
    ^ list (List.map (deep_ty_def span ctx tenv) inputs)
    ^ " "
    ^ deep_ty_def span ctx tenv output
    ^ " rfl rfl");
  F.pp_print_space fmt ();
  F.pp_open_hovbox fmt ctx.indent_incr;
  List.iter
    (fun print ->
      F.pp_print_string fmt "(.cons ";
      print fmt;
      F.pp_print_space fmt ())
    args;
  F.pp_print_string fmt ".nil";
  List.iter (fun _ -> F.pp_print_string fmt ")") args;
  F.pp_close_box fmt ();
  F.pp_print_string fmt ")";
  F.pp_close_box fmt ()

(** Print a constructor node:
    {[
      (.ctor TypeName.T v [targs] [cargs] [field types] rfl ARGS)
    ]} *)
and extract_deep_ctor (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fresh : unit -> fvar_id) (env : denv)
    (fmt : F.formatter) (info : deep_adt_info)
    (variant_id : VariantId.id option) (args : texpr list) : unit =
  let fields =
    type_decl_get_instantiated_fields_types info.info.decl variant_id
      info.generics
  in
  let vid = Option.fold ~none:0 ~some:VariantId.to_int variant_id in
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt
    ("(.ctor " ^ info.info.ref ^ " " ^ string_of_int vid ^ " "
    ^ deep_adt_args span ctx tenv info.info info.generics
    ^ " ["
    ^ String.concat ", " (List.map (deep_ty_def span ctx tenv) fields)
    ^ "] rfl");
  F.pp_print_space fmt ();
  extract_deep_exprs span ctx tenv fresh env fmt (List.combine args fields);
  F.pp_print_string fmt ")";
  F.pp_close_box fmt ()

(** Print a match with a deep eliminator:
    {[
      (.match_ TypeName.T [targs] [cargs] [[field types], ...] rfl SCRUT
       (.cons BRANCH_0
       (.cons BRANCH_1
       .nil)))
    ]}
    [brs]: for every variant, in order, the variables bound by the branch (the
    fields of the variant) and the body of the branch. *)
and extract_deep_match (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fresh : unit -> fvar_id) (env : denv)
    (fmt : F.formatter) ?(expected : ty option) (scrut : texpr)
    (scrut_expected : ty option) (info : deep_adt_info)
    (brs : (fvar list * texpr) list) : unit =
  let shape =
    "["
    ^ String.concat ", "
        (List.map
           (fun (vs, _) ->
             "["
             ^ String.concat ", "
                 (List.map
                    (fun (v : fvar) -> deep_ty_def span ctx tenv v.ty)
                    vs)
             ^ "]")
           brs)
    ^ "]"
  in
  F.pp_open_vbox fmt 0;
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt
    ("(.match_ " ^ info.info.ref ^ " "
    ^ deep_adt_args span ctx tenv info.info info.generics
    ^ " " ^ shape ^ " rfl");
  F.pp_print_space fmt ();
  extract_deep_texpr span ctx tenv fresh env fmt ?expected:scrut_expected scrut;
  F.pp_close_box fmt ();
  F.pp_print_cut fmt ();
  F.pp_open_vbox fmt 0;
  List.iter
    (fun (vs, body) ->
      F.pp_print_string fmt "(.cons ";
      let ctx, env = bind_vars span ctx env vs in
      F.pp_open_hovbox fmt ctx.indent_incr;
      extract_deep_texpr span ctx tenv fresh env fmt ?expected body;
      F.pp_close_box fmt ();
      F.pp_print_cut fmt ())
    brs;
  F.pp_print_string fmt ".nil";
  List.iter (fun _ -> F.pp_print_string fmt ")") brs;
  F.pp_close_box fmt ();
  F.pp_print_string fmt ")";
  F.pp_close_box fmt ()

(** Print nested lambdas: [(.lam T1 p1 (.lam T2 p2 body))] *)
and extract_deep_lambdas (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fresh : unit -> fvar_id) (env : denv)
    (fmt : F.formatter) ?(expected : ty option) (e : texpr) (xl : tpat list)
    (body : texpr) : unit =
  (* All the patterns must be supported, otherwise we print the whole lambda
     through the escape hatch *)
  let pats = List.map (deep_pat span ctx) xl in
  if List.exists Option.is_none pats then
    extract_deep_escape span ctx tenv env fmt
      (Option.value expected ~default:e.ty)
      e
  else
    let pats = List.map Option.get pats in
    F.pp_open_hovbox fmt ctx.indent_incr;
    let ctx, env =
      List.fold_left2
        (fun (ctx, env) (vs, ppat) (p : tpat) ->
          F.pp_print_string fmt ("(.lam " ^ deep_ty_def span ctx tenv p.ty ^ " ");
          ppat fmt;
          F.pp_print_space fmt ();
          bind_vars span ctx env vs)
        (ctx, env) pats xl
    in
    (* The expected type of the body: we peel one arrow per binder *)
    let body_expected =
      List.fold_left
        (fun (expected : ty option) _ ->
          match expected with
          | Some (TArrow (_, ty)) -> Some ty
          | _ -> None)
        expected pats
    in
    extract_deep_texpr span ctx tenv fresh env fmt ?expected:body_expected body;
    List.iter (fun _ -> F.pp_print_string fmt ")") pats;
    F.pp_close_box fmt ()

(** Print an [if] condition.

    The comparisons [=], [<], [<=], [>], [>=] are printed by the shallow printer
    with the infix notations, which Lean elaborates to propositions: we use the
    dedicated constructors of [Cond]. All the other conditions are boolean
    expressions, which the shallow [if] turns into [b = true]: we use
    [Cond.bool]. *)
and extract_deep_cond (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fresh : unit -> fvar_id) (env : denv)
    (fmt : F.formatter) (scrut : texpr) : unit =
  let app, args = destruct_apps scrut in
  match (app.e, args) with
  | Qualif { id = FunOrOp (Unop (Not None)); _ }, [ c ] ->
      (* [if ¬ c] elaborates to [ite (¬ ...)] *)
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt "(.not";
      F.pp_print_space fmt ();
      extract_deep_cond span ctx tenv fresh env fmt c;
      F.pp_print_string fmt ")";
      F.pp_close_box fmt ()
  | _ ->
      let cons =
        match (app.e, args) with
        | ( Qualif
              {
                id = FunOrOp (Binop ((Eq _ | Lt _ | Le _ | Gt _ | Ge _) as op));
                _;
              },
            [ _; _ ] ) ->
            Some
              (match op with
              | Eq _ -> ".eq"
              | Lt _ -> ".lt"
              | Le _ -> ".le"
              | Gt _ -> ".gt"
              | Ge _ -> ".ge"
              | _ -> [%internal_error] span)
        | _ -> None
      in
      F.pp_open_hovbox fmt ctx.indent_incr;
      (match cons with
      | Some cons ->
          F.pp_print_string fmt ("(" ^ cons);
          List.iter
            (fun arg ->
              F.pp_print_space fmt ();
              extract_deep_texpr span ctx tenv fresh env fmt arg)
            args;
          F.pp_print_string fmt ")"
      | None ->
          F.pp_print_string fmt "(.bool";
          F.pp_print_space fmt ();
          extract_deep_texpr span ctx tenv fresh env fmt scrut;
          F.pp_print_string fmt ")");
      F.pp_close_box fmt ()

(** Print an application (or a top-level qualifier). *)
and extract_deep_app (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fresh : unit -> fvar_id) (env : denv)
    (fmt : F.formatter) ?(expected : ty option) (e : texpr) : unit =
  let app, args = destruct_apps e in
  let print_simple (cons : string) (args : texpr list) : unit =
    F.pp_open_hovbox fmt ctx.indent_incr;
    F.pp_print_string fmt ("(" ^ cons);
    List.iter
      (fun arg ->
        F.pp_print_space fmt ();
        extract_deep_texpr span ctx tenv fresh env fmt arg)
      args;
    F.pp_print_string fmt ")";
    F.pp_close_box fmt ()
  in
  let eta_leaf ?(unfold = false) ?(inst : fun_instance option) (q : qualif) :
      unit =
    let mk_shallow (args : texpr list) : texpr =
      [%add_loc] mk_apps span app args
    in
    (* The instance of the closed world the call refers to, when it is applied
       to all its arguments *)
    let inst =
      match inst with
      | Some i when List.length i.inst_inputs = List.length args ->
          Some i.inst_ctor
      | _ -> None
    in
    extract_deep_eta_leaf span ctx tenv fresh env fmt ~unfold ?inst
      (qualif_tag ctx q) mk_shallow args expected
  in
  (* A call to a function with trait clauses at trait instances (no trait
     clause of the enclosing definition): the Lean model of the function may
     unfold, at these instances, to calls of the closed world
     ([deep_unfold%], [Aeneas/Deep/Model.lean]) *)
  let at_trait_instances (generics : generic_args) : bool =
    generics.trait_refs <> []
    && List.for_all
         (fun (tr : trait_ref) ->
           match tr.trait_id with
           | TraitImpl _ -> true
           | _ -> false)
         generics.trait_refs
  in
  match (app.e, args) with
  | Qualif { id = LoopOp; _ }, [ _; _ ] -> print_simple ".loop" args
  | ( Qualif { id = FunOrOp (Binop (Eq _ | Lt _ | Le _ | Gt _ | Ge _)); _ },
      [ _; _ ] ) ->
      (* The comparisons are printed with infix notations which Lean elaborates
         to propositions: in a boolean context, the shallow code coerces them
         with [decide]. *)
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt "(.decide";
      F.pp_print_space fmt ();
      extract_deep_cond span ctx tenv fresh env fmt e;
      F.pp_print_string fmt ")";
      F.pp_close_box fmt ()
  | Qualif { id = FunOrOp (Binop binop); _ }, [ _; _ ]
    when Option.is_some (deep_binop binop) ->
      print_simple (Option.get (deep_binop binop)) args
  | Qualif { id = FunOrOp (Unop unop); _ }, [ _ ]
    when Option.is_some (deep_unop unop) ->
      print_simple (Option.get (deep_unop unop)) args
  | Qualif { id = FunOrOp (Fun (Pure Assert)); _ }, [ cond ] ->
      (* [massert] takes a proposition: the condition is handled like the
         condition of an [if] *)
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt "(.assert";
      F.pp_print_space fmt ();
      extract_deep_cond span ctx tenv fresh env fmt cond;
      F.pp_print_string fmt ")";
      F.pp_close_box fmt ()
  | Qualif _, [ arg ] when is_result_ok app ->
      let expected = Option.bind expected unwrap_result_ty in
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt "(.ok";
      F.pp_print_space fmt ();
      extract_deep_texpr span ctx tenv fresh env fmt ?expected arg;
      F.pp_print_string fmt ")";
      F.pp_close_box fmt ()
  | Qualif _, [ ({ e = Qualif _; _ } as err) ] when is_result_fail app ->
      (* The error is a closed term: we print it shallowly *)
      let ty =
        match Option.bind expected unwrap_result_ty with
        | Some ty -> ty
        | None -> (
            match unwrap_result_ty e.ty with
            | Some ty -> ty
            | None -> [%craise] span "Unexpected type for a failure")
      in
      F.pp_print_string fmt ("(.fail " ^ deep_ty_def span ctx tenv ty ^ " ");
      extract_texpr span ctx fmt ~inside:true ~inside_do:false err;
      F.pp_print_string fmt ")"
  | Qualif { id = AdtCons { adt_id; variant_id = None }; generics }, _
    when type_is_tuple_like ctx (TAdt (adt_id, empty_generic_args)) -> (
      (* Tuples, and the tuple structs (which are tuples, a single field being
         the field itself). The expected types of the components are the
         field types of the tuple struct, or the components of the expected
         tuple type. *)
      let component_tys =
        match adt_id with
        | TAdtId id -> (
            match TypeDeclId.Map.find_opt id ctx.trans_types with
            | Some decl ->
                type_decl_get_instantiated_fields_types decl None generics
            | None -> List.map (fun (a : texpr) -> a.ty) args)
        | _ -> (
            match expected with
            | Some (TAdt (TTuple, { types; _ }))
              when List.length types = List.length args -> types
            | _ -> List.map (fun (a : texpr) -> a.ty) args)
      in
      match (args, component_tys) with
      | [], _ -> F.pp_print_string fmt ".unitLit"
      | [ arg ], [ ty ] ->
          extract_deep_texpr span ctx tenv fresh env fmt ~expected:ty arg
      | _ when List.length args = List.length component_tys ->
          F.pp_open_hovbox fmt ctx.indent_incr;
          F.pp_print_string fmt "(.tuple";
          F.pp_print_space fmt ();
          extract_deep_exprs span ctx tenv fresh env fmt
            (List.combine args component_tys);
          F.pp_print_string fmt ")";
          F.pp_close_box fmt ()
      | _ ->
          (* Partial application of the constructor *)
          let q = { id = AdtCons { adt_id; variant_id = None }; generics } in
          let mk_shallow (args : texpr list) : texpr =
            [%add_loc] mk_apps span app args
          in
          extract_deep_eta_leaf span ctx tenv fresh env fmt (qualif_tag ctx q)
            mk_shallow args expected)
  | ( Qualif
        {
          id = AdtCons { adt_id = TBuiltin TLoopResult; variant_id = Some vid };
          _;
        },
      [ arg ] )
    when (vid = loop_result_continue_id || vid = loop_result_break_id)
         && Option.is_some
              (try_unwrap_loop_result (Option.value expected ~default:e.ty)) ->
      let a, b =
        Option.get
          (try_unwrap_loop_result (Option.value expected ~default:e.ty))
      in
      let cons, expected =
        if vid = loop_result_continue_id then (".continue_", a)
        else (".break_", b)
      in
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt
        ("(" ^ cons ^ " "
        ^ deep_ty_def span ctx tenv a
        ^ " "
        ^ deep_ty_def span ctx tenv b);
      F.pp_print_space fmt ();
      extract_deep_texpr span ctx tenv fresh env fmt ~expected arg;
      F.pp_print_string fmt ")";
      F.pp_close_box fmt ()
  | ( Qualif ({ id = AdtCons { adt_id = TAdtId id; variant_id }; generics } as q),
      _ ) -> (
      (* A constructor of the closed world applied to all its arguments: a
         constructor node *)
      match closed_type_info id with
      | Some info
        when info.has_variants
             && List.length
                  (type_decl_get_instantiated_fields_types info.decl variant_id
                     generics)
                = List.length args ->
          extract_deep_ctor span ctx tenv fresh env fmt { info; generics }
            variant_id args
      | _ -> eta_leaf q)
  | ( Qualif ({ id = Proj { adt_id = TAdtId id; field_id }; generics } as q),
      [ arg ] ) -> (
      (* A projection on a structure of the closed world *)
      match closed_type_info id with
      | Some info when info.has_variants -> (
          match info.decl.kind with
          | Struct _ ->
              let fields =
                type_decl_get_instantiated_fields_types info.decl None generics
              in
              let field_ty =
                [%unwrap_with_span] span
                  (List.nth_opt fields (FieldId.to_int field_id))
                  "Invalid field"
              in
              F.pp_open_hovbox fmt ctx.indent_incr;
              F.pp_print_string fmt
                ("(.proj " ^ info.ref ^ " "
                ^ string_of_int (FieldId.to_int field_id)
                ^ " "
                ^ deep_adt_args span ctx tenv info generics
                ^ " "
                ^ deep_ty_def span ctx tenv field_ty
                ^ " rfl");
              F.pp_print_space fmt ();
              extract_deep_texpr span ctx tenv fresh env fmt
                ~expected:(TAdt (TAdtId id, generics))
                arg;
              F.pp_print_string fmt ")";
              F.pp_close_box fmt ()
          | _ -> eta_leaf q)
      | _ -> eta_leaf q)
  | ( Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, None))); generics },
      [ ({ ty = TAdt (TBuiltin TArray, { types = [ t ]; const_generics = [ n ]; _ }); _ } as a); r ] )
    when is_range_index_mut span ctx fid generics ->
      (* [&mut a[r]] on an array at a [Range<usize>]: the primitive of the mutable sub-slice,
         whose bind the compiler turns into a borrow *)
      let slice = mk_array_or_slice_ty Slice t [] in
      extract_deep_call span ctx tenv fresh env fmt "(.prim .arrayIndexRangeMut)" [ t ] [ n ]
        [ a.ty; r.ty ]
        (mk_result_ty (mk_simpl_tuple_ty [ slice; mk_arrow slice a.ty ]))
        [ a; r ]
  | ( Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, None))); generics },
      [ r ] )
    when Option.is_some (range_next_ty span ctx fid generics) ->
      (* [Range<T>::next] at an unsigned type: the primitive at the type *)
      extract_deep_call span ctx tenv fresh env fmt
        ("(.prim (.rangeNext ." ^ Option.get (range_next_ty span ctx fid generics) ^ "))")
        [] [] [ r.ty ] e.ty [ r ]
  | ( Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, None))); _ },
      [
        ({ e = FVar _ | Const _; ty = TLiteral (TInt _ | TUInt _) } as x);
        ({ e = FVar _ | Const _; _ } as y);
      ] )
    when is_scalar_min ctx fid ->
      (* [x.min(y)] on a scalar type: its Lean model, [if y < x then y else x] *)
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt "(.ite (.lt";
      F.pp_print_space fmt ();
      extract_deep_texpr span ctx tenv fresh env fmt ~expected:x.ty y;
      F.pp_print_space fmt ();
      extract_deep_texpr span ctx tenv fresh env fmt ~expected:x.ty x;
      F.pp_print_string fmt ")";
      F.pp_print_space fmt ();
      extract_deep_texpr span ctx tenv fresh env fmt ~expected:x.ty y;
      F.pp_print_space fmt ();
      extract_deep_texpr span ctx tenv fresh env fmt ~expected:x.ty x;
      F.pp_print_string fmt ")";
      F.pp_close_box fmt ()
  | ( Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, None))); generics },
      [ c; r ] )
    when Option.is_some (range_index span ctx fid generics) -> (
      (* [&c[r]] on a slice or an array (viewed as a slice) at a
         [Range<usize>]: the primitive [sliceIndexRange]; at [RangeFull]: the
         slice itself *)
      let elem, array =
        match c.ty with
        | TAdt (TBuiltin TArray, { types = [ t ]; const_generics = [ n ]; _ })
          -> (t, Some n)
        | TAdt (TBuiltin TSlice, { types = [ t ]; _ }) -> (t, None)
        | _ -> [%craise] span "Unexpected type for an index at a range"
      in
      let slice = mk_array_or_slice_ty Slice elem [] in
      let print_slice fmt =
        match array with
        | None -> extract_deep_texpr span ctx tenv fresh env fmt ~expected:slice c
        | Some n ->
            extract_deep_call span ctx tenv fresh env fmt "(.prim .arrayToSlice)"
              [ elem ] [ n ] [ c.ty ] slice [ c ]
      in
      match range_index span ctx fid generics with
      | Some RangeUsize ->
          extract_deep_call_gen span ctx tenv fmt "(.prim .sliceIndexRange)"
            [ elem ] [] [ slice; r.ty ] (mk_result_ty slice)
            [
              print_slice;
              (fun fmt ->
                extract_deep_texpr span ctx tenv fresh env fmt ~expected:r.ty r);
            ]
      | _ ->
          F.pp_open_hovbox fmt ctx.indent_incr;
          F.pp_print_string fmt "(.ok";
          F.pp_print_space fmt ();
          print_slice fmt;
          F.pp_print_string fmt ")";
          F.pp_close_box fmt ())
  | ( Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, None))); _ },
      [
        ({ e = FVar _; ty = TAdt (TBuiltin TSlice, { types = [ t ]; _ }) } as
         dst);
        ({ e = FVar _; _ } as src);
      ] )
    when is_builtin_fun ctx fid "core.slice.Slice.copy_from_slice" ->
      (* [dst.copy_from_slice(src)]: its Lean model, the source when the
         lengths are equal (the backward function of the borrow of [dst] then
         copies it) *)
      let len fmt (x : texpr) =
        extract_deep_call span ctx tenv fresh env fmt "(.prim .sliceLen)" [ t ]
          [] [ dst.ty ] mk_usize_ty [ x ]
      in
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt "(.ite (.eq";
      F.pp_print_space fmt ();
      len fmt dst;
      F.pp_print_space fmt ();
      len fmt src;
      F.pp_print_string fmt ")";
      F.pp_print_space fmt ();
      F.pp_print_string fmt "(.ok";
      F.pp_print_space fmt ();
      extract_deep_texpr span ctx tenv fresh env fmt ~expected:dst.ty src;
      F.pp_print_string fmt ")";
      F.pp_print_space fmt ();
      F.pp_print_string fmt
        ("(.fail " ^ deep_ty_def span ctx tenv dst.ty ^ " .panic))");
      F.pp_close_box fmt ()
  | ( Qualif { id = FunOrOp (Fun (FromLlbc (FunId fid, None))); _ },
      [ ({ ty = TLiteral (TInt _ | TUInt _); _ } as a); _ ] )
    when Option.is_some (wrapping_builtin ctx fid) ->
      (* The wrapping arithmetic of the integers ([u64::wrapping_sub], ...): a
         pure operation, as the bitwise ones *)
      let ty = ty_as_integer span a.ty in
      print_simple
        (".scalarBitop ."
        ^ Option.get (wrapping_builtin ctx fid)
        ^ " " ^ scalar_ty_str ty)
        args
  | Qualif ({ id = FunOrOp (Fun (FromLlbc (FunId fid, lp))); generics } as q), _
    -> (
      (* A call to a function of the closed world, applied to all its
         arguments: a call node. The input and output types are the signature
         instantiated with the generic arguments of the call. *)
      match closed_fun_info fid lp with
      | Some info
        when List.length args = List.length info.fun_decl.signature.inputs
             && prim_impl_matches span ctx info generics ->
          let subst =
            make_subst_from_generics info.fun_decl.signature.generics generics
          in
          let isig = fun_sig_substitute subst info.fun_decl.signature in
          let sig_ok =
            match info.prim_impl with
            | Some { signature = Some (inputs, output); _ } ->
                List.map (deep_ty_def span ctx tenv) isig.inputs = inputs
                && deep_ty_def span ctx tenv isig.output = output
            | _ -> true
          in
          if not sig_ok then eta_leaf ~unfold:(at_trait_instances generics) q
          else
            let targs = filter_type_args info.keep_fun_types generics.types in
            (* The primitives at fixed trait instances keep only the type
               arguments the instances do not fix *)
            let targs =
              match info.prim_impl with
              | Some spec -> List.filteri (fun i _ -> i < spec.keep_targs) targs
              | None -> targs
            in
            extract_deep_call span ctx tenv fresh env fmt info.fun_ref targs
              generics.const_generics isig.inputs isig.output args
      | _ ->
          let inst =
            fun_instance_of span ctx fid lp generics
          in
          eta_leaf ~unfold:(at_trait_instances generics) ?inst q)
  | ( Qualif { id = FunOrOp (Fun (Pure ToResult)); _ },
      [
        {
          e =
            App
              ( {
                  e =
                    Qualif
                      {
                        id = FunOrOp (Fun (FromLlbc (FunId fid, None)));
                        generics = { types = [ t ]; const_generics = [ n ]; _ };
                      };
                  _;
                },
                a );
          _;
        };
      ] )
    when is_builtin_fun ctx fid "Array.to_slice_mut" ->
      (* [lift (Array.to_slice_mut a)] ([as_mut_slice], a pure pair lifted into
         [Result]): a single primitive, so that the compiler recognises the
         borrow idiom *)
      let container = mk_array_or_slice_ty Array t [ n ] in
      let slice = mk_array_or_slice_ty Slice t [] in
      extract_deep_call span ctx tenv fresh env fmt "(.prim .arrayToSliceMut)"
        [ t ] [ n ] [ container ]
        (mk_result_ty (mk_simpl_tuple_ty [ slice; mk_arrow slice container ]))
        [ a ]
  | ( Qualif
        { id = FunOrOp (Fun (Pure ToResult)); generics = { types = [ t ]; _ } },
      [ _ ] ) ->
      (* [toResult x] is [lift x] *)
      extract_deep_call span ctx tenv fresh env fmt "(.prim .lift)" [ t ] []
        [ t ] (mk_result_ty t) args
  | ( Qualif
        {
          id = FunOrOp (Fun (Pure (IndexAtIndex kind)));
          generics = { types = [ t ]; const_generics; _ };
        },
      [ _; _ ] )
    when (kind = Slice && const_generics = [])
         || (kind = Array && List.length const_generics = 1) ->
      let container = mk_array_or_slice_ty kind t const_generics in
      extract_deep_call span ctx tenv fresh env fmt
        (if kind = Array then "(.prim .arrayIndex)" else "(.prim .sliceIndex)")
        [ t ] const_generics [ container; mk_usize_ty ] (mk_result_ty t) args
  | ( Qualif
        {
          id = FunOrOp (Fun (Pure (UpdateAtIndex kind)));
          generics = { types = [ t ]; const_generics; _ };
        },
      [ _; _; _ ] )
    when (kind = Slice && const_generics = [])
         || (kind = Array && List.length const_generics = 1) ->
      let container = mk_array_or_slice_ty kind t const_generics in
      extract_deep_call span ctx tenv fresh env fmt
        (if kind = Array then "(.prim .arrayUpdate)" else "(.prim .sliceUpdate)")
        [ t ] const_generics
        [ container; mk_usize_ty; t ]
        (mk_result_ty container) args
  | ( Qualif
        {
          id = FunOrOp (Fun (Pure (IndexMutAtIndex kind)));
          generics = { types = [ t ]; const_generics; _ };
        },
      [ _; _ ] )
    when (kind = Slice && const_generics = [])
         || (kind = Array && List.length const_generics = 1) ->
      let container = mk_array_or_slice_ty kind t const_generics in
      extract_deep_call span ctx tenv fresh env fmt
        (if kind = Array then "(.prim .arrayIndexMut)"
         else "(.prim .sliceIndexMut)")
        [ t ] const_generics [ container; mk_usize_ty ]
        (mk_result_ty (mk_simpl_tuple_ty [ t; mk_arrow t container ]))
        args
  | Qualif ({ id = Global gid; generics } as q), [] -> (
      (* A global of the closed world *)
      match closed_global_info gid with
      | Some info ->
          let subst = make_subst_from_generics info.global.generics generics in
          let ty = ty_substitute subst info.global.ty in
          let list (l : string list) = "[" ^ String.concat ", " l ^ "]" in
          F.pp_print_string fmt
            ("(.global " ^ info.global_ctor ^ " "
            ^ list (List.map (deep_ty_def span ctx tenv) generics.types)
            ^ " "
            ^ list
                (List.map
                   (fun cg ->
                     [%unwrap_with_span] span (deep_cg span ctx tenv cg)
                       "Could not compute the const-generic descriptor")
                   generics.const_generics)
            ^ " "
            ^ deep_ty_def span ctx tenv ty
            ^ " rfl)")
      | None -> eta_leaf q)
  | Qualif q, _ -> eta_leaf q
  | _, [] -> extract_deep_texpr span ctx tenv fresh env fmt ?expected app
  | _, _ ->
      (* Regular application: [(.app (.app f a) b)] *)
      F.pp_open_hovbox fmt ctx.indent_incr;
      List.iter (fun _ -> F.pp_print_string fmt "(.app ") args;
      extract_deep_texpr span ctx tenv fresh env fmt app;
      List.iter
        (fun arg ->
          F.pp_print_space fmt ();
          extract_deep_texpr span ctx tenv fresh env fmt arg;
          F.pp_print_string fmt ")")
        args;
      F.pp_close_box fmt ()

(** Print a leaf eta-expanded over its arguments, applied to the deep arguments:
    {[
      (.app (.app (.leaf TAG TY (fun (x : T1) (y : T2) => (SHALLOW : T))) x') y')
    ]}
    [mk_shallow] builds the shallow expression from the (fresh) variables
    standing for the arguments. [expected] is the type of the whole application,
    if known. With [unfold], the same through the elaborator [deep_unfold%],
    which tries the Lean model of the function first, then the instance [inst]
    of the closed world (see {!fun_instance}), if any:
    {[
      (deep_unfold% TAG TY (fun (x : T1) (y : T2) => (SHALLOW : T)) [x', y'] FunName.INST)
    ]} *)
and extract_deep_eta_leaf (span : Meta.span) (ctx : extraction_ctx)
    (tenv : deep_tyenv) (fresh : unit -> fvar_id) (env : denv)
    (fmt : F.formatter) ?(unfold = false) ?(inst : string option)
    (tag : string) (mk_shallow : texpr list -> texpr) (args : texpr list)
    (expected : ty option) : unit =
  (* Fresh variables for the arguments *)
  let vars =
    List.map
      (fun (a : texpr) -> { id = fresh (); basename = None; ty = a.ty })
      args
  in
  let ctx', names = ctx_add_vars span vars ctx in
  (* Remark: for the type annotation, we use the expected type when we know
     it (from the enclosing binder, or from the signature of the function),
     and otherwise the type computed by [mk_shallow] (which, for applications,
     derives it from the type of the head): the type annotations of the
     application nodes are not always reliable after the micro-passes. *)
  let shallow = mk_shallow (List.map mk_texpr_from_fvar vars) in
  let shallow =
    match expected with
    | Some ty -> { shallow with ty }
    | None -> shallow
  in
  let leaf_ty = mk_arrows (List.map (fun (v : fvar) -> v.ty) vars) shallow.ty in
  F.pp_open_hovbox fmt ctx.indent_incr;
  if not unfold then List.iter (fun _ -> F.pp_print_string fmt "(.app ") args;
  (* The leaf *)
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt
    ((if unfold then "(deep_unfold% " else "(.leaf ") ^ tag);
  F.pp_print_space fmt ();
  F.pp_print_string fmt (deep_ty_def span ctx tenv leaf_ty);
  F.pp_print_space fmt ();
  if args <> [] then (
    F.pp_open_hovbox fmt ctx.indent_incr;
    F.pp_print_string fmt "(fun";
    List.iter2
      (fun name (v : fvar) ->
        F.pp_print_space fmt ();
        F.pp_print_string fmt ("(" ^ name ^ " : ");
        extract_ty span ctx' fmt TypeDeclId.TreeSet.empty ~inside:false v.ty;
        F.pp_print_string fmt ")")
      names vars;
    F.pp_print_space fmt ();
    F.pp_print_string fmt "=>";
    F.pp_close_box fmt ();
    F.pp_print_space fmt ());
  extract_annotated_shallow span ctx' fmt shallow;
  if args <> [] then F.pp_print_string fmt ")";
  if not unfold then F.pp_print_string fmt ")";
  F.pp_close_box fmt ();
  (* The arguments *)
  if unfold then (
    F.pp_print_space fmt ();
    F.pp_print_string fmt "[";
    Collections.List.iter_link
      (fun () ->
        F.pp_print_string fmt ",";
        F.pp_print_space fmt ())
      (fun arg -> extract_deep_texpr span ctx tenv fresh env fmt arg)
      args;
    F.pp_print_string fmt "]";
    (match inst with
    | Some ctor ->
        F.pp_print_space fmt ();
        F.pp_print_string fmt ctor
    | None -> ());
    F.pp_print_string fmt ")")
  else
    List.iter
      (fun arg ->
        F.pp_print_space fmt ();
        extract_deep_texpr span ctx tenv fresh env fmt arg;
        F.pp_print_string fmt ")")
      args;
  F.pp_close_box fmt ()

(** {1 Declarations} *)

(** Print the explicit generic parameters of a function, as computed by
    {!Extract.extract_fun_parameters}. *)
let extract_explicit_params (fmt : F.formatter)
    (all_params : (explicit * string) list) : unit =
  List.iter
    (fun (e, name) ->
      if e = Explicit then (
        F.pp_print_space fmt ();
        F.pp_print_string fmt name))
    all_params

(** A formatter which discards its output *)
let null_formatter () : F.formatter =
  F.make_formatter (fun _ _ _ -> ()) (fun () -> ())

(** Print the deep term and the denotation theorem for a declaration (a function
    or a global) with a body.

    - [def_name]: the name of the (shallow) declaration
    - [unfold]: if [true], the proof of the theorem starts by unfolding the
      declaration (recursive definitions, globals)
    - [comment]: prints the comment which links the deep term to the Rust
      declaration

    The body is printed twice: a first time to a null formatter, to discover the
    types which the descriptors can not express (they become type variables,
    listed in the type environment printed in the header), and a second time for
    real. *)
let extract_decl_deep (ctx : extraction_ctx) (fmt : F.formatter) ~(id : id)
    ~(def_name : string) ~(unfold : bool) ~(comment : unit -> unit)
    (def : fun_decl) : unit =
  let span = def.item_meta.span in
  match def.body with
  | None -> ()
  | Some body ->
      [%ltrace "Extracting the deep term of: " ^ def_name];
      (* The names of the deep term and of the theorem were registered in the
         names map (see [ctx_add_deep_names]) *)
      let deep_name = ctx_get_deep_term span id ctx in
      let deep_eq_name = ctx_get_deep_eq span id ctx in
      (* Open the binders *)
      let _, fresh = FVarId.fresh_stateful_generator () in
      let _, body = open_all_fun_body fresh span body in
      (* Replace the ignored input patterns by variables: we need to name all
         the inputs in the theorem *)
      let body =
        {
          body with
          inputs =
            List.map
              (tpat_replace_ignored_vars_with_free_vars fresh)
              body.inputs;
        }
      in
      let def = { def with body = Some body } in
      let input_vars =
        List.map (fun p -> fst ([%add_loc] as_pat_open span p)) body.inputs
      in
      let ctx_g, type_params, cg_params, trait_clauses =
        ctx_add_generic_params span def.item_meta.name Item
          def.signature.llbc_generics def.signature.generics ctx
      in
      (* The type environment and the body printer *)
      let tenv = mk_deep_tyenv def.signature.generics true in
      let print_body (fmt : F.formatter) : unit =
        let ctx_b, env = bind_vars span ctx_g [] input_vars in
        F.pp_open_hovbox fmt ctx.indent_incr;
        if texpr_num_lets body.body > deep_max_lets then
          (* The body is too long for a deep term: escape hatch *)
          extract_deep_escape span ctx_b tenv env fmt def.signature.output
            body.body
        else
          extract_deep_texpr span ctx_b tenv fresh env fmt
            ~expected:def.signature.output body.body;
        F.pp_close_box fmt ()
      in
      (* First pass: compute the type environment *)
      let input_tys =
        List.map (deep_ty_def span ctx_g tenv) def.signature.inputs
      in
      let output_ty = deep_ty_def span ctx_g tenv def.signature.output in
      let null_fmt = null_formatter () in
      print_body null_fmt;
      F.pp_print_flush null_fmt ();
      (*
       * The deep term
       *)
      F.pp_print_break fmt 0 0;
      comment ();
      F.pp_print_space fmt ();
      (* Open a vbox so that every line after the first one gets indented *)
      F.pp_open_vbox fmt ctx.indent_incr;
      (* The header:
         [def NAME.deep GENERICS : Aeneas.Deep.Expr TypeName ⟨[T1, ...], [N1, ...]⟩ [T1, ..., Tn] T :=] *)
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt ("def " ^ deep_name);
      F.pp_print_space fmt ();
      let space = ref true in
      (let space = Some space in
       extract_generic_params span ctx_g fmt TypeDeclId.TreeSet.empty ~space
         Item def.signature.generics (Some def.signature.explicit_info)
         type_params cg_params trait_clauses);
      insert_req_space fmt space;
      F.pp_print_string fmt ":";
      F.pp_print_space fmt ();
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt
        (deep_prefix ^ "Expr " ^ type_name_enum ^ " " ^ fun_name_enum ^ " "
       ^ global_name_enum);
      F.pp_print_space fmt ();
      extract_deep_tyenv span ctx_g fmt tenv;
      F.pp_print_space fmt ();
      F.pp_print_string fmt ("[" ^ String.concat ", " input_tys ^ "]");
      F.pp_print_space fmt ();
      F.pp_print_string fmt output_ty;
      F.pp_close_box fmt ();
      F.pp_print_space fmt ();
      F.pp_print_string fmt ":=";
      F.pp_close_box fmt ();
      F.pp_print_space fmt ();
      (* The body: the inputs are the initial environment *)
      print_body fmt;
      (* Close the vbox *)
      F.pp_close_box fmt ();
      F.pp_print_break fmt 0 0;
      (*
       * The theorem
       *)
      F.pp_print_break fmt 0 0;
      F.pp_open_vbox fmt ctx.indent_incr;
      (* The header: [theorem NAME.deep_eq GENERICS (x : T) ... :] *)
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt ("theorem " ^ deep_eq_name);
      F.pp_print_space fmt ();
      let space = ref true in
      let _, ctx_body, all_params = extract_fun_parameters space ctx fmt def in
      insert_req_space fmt space;
      F.pp_print_string fmt ":";
      F.pp_close_box fmt ();
      F.pp_print_space fmt ();
      (* The statement:
         [f G x y = Aeneas.Deep.Expr.denote (f.deep G) (x ::ₑ y ::ₑ Aeneas.Deep.Env.nil)] *)
      let input_names =
        List.map (fun (v : fvar) -> ctx_get_var span v.id ctx_body) input_vars
      in
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt def_name;
      extract_explicit_params fmt all_params;
      List.iter
        (fun name ->
          F.pp_print_space fmt ();
          F.pp_print_string fmt name)
        input_names;
      F.pp_close_box fmt ();
      F.pp_print_space fmt ();
      F.pp_print_string fmt "=";
      F.pp_print_space fmt ();
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt (deep_prefix ^ "Expr.denote");
      F.pp_print_space fmt ();
      F.pp_print_string fmt ("(" ^ deep_name);
      extract_explicit_params fmt all_params;
      F.pp_print_string fmt ")";
      F.pp_print_space fmt ();
      F.pp_print_string fmt "(";
      List.iter (fun name -> F.pp_print_string fmt (name ^ " ::ₑ ")) input_names;
      F.pp_print_string fmt (deep_prefix ^ "Env.nil)");
      F.pp_close_box fmt ();
      F.pp_close_box fmt ();
      F.pp_print_space fmt ();
      (* The proof: recursive definitions need to be unfolded once *)
      F.pp_open_hovbox fmt ctx.indent_incr;
      F.pp_print_string fmt ":= by";
      F.pp_print_space fmt ();
      if unfold then F.pp_print_string fmt ("unfold " ^ def_name ^ "; ");
      F.pp_print_string fmt "deep_rfl";
      F.pp_close_box fmt ();
      (* Close the vbox *)
      F.pp_close_box fmt ();
      F.pp_print_break fmt 0 0

(** Print the deep term and the denotation theorem for a (transparent) function
    declaration. *)
let extract_fun_decl_deep (ctx : extraction_ctx) (fmt : F.formatter)
    (kind : decl_kind) (def : fun_decl) : unit =
  let span = def.item_meta.span in
  [%sanity_check] span (not def.is_global_decl_body);
  let def_name = ctx_get_local_function span def.def_id def.loop_id ctx in
  let id = FunId (FromLlbc (Pure.FunId def.def_id, def.loop_id)) in
  (* Recursive definitions are not definitionally equal to their bodies: the
     proof unfolds them once *)
  extract_decl_deep ctx fmt ~id ~def_name
    ~unfold:(decl_is_from_rec_group kind)
    ~comment:(fun () -> extract_fun_comment ctx fmt def)
    def

(** Print the deep term and the denotation theorem for a (transparent) global
    declaration. [body] is the translation of the initializer of the global. *)
let extract_global_decl_deep (ctx : extraction_ctx) (fmt : F.formatter)
    (global : global_decl) (body : fun_decl) : unit =
  let span = global.span in
  let def_name = ctx_get_global span global.def_id ctx in
  let comment () =
    let name =
      if !Config.extract_external_name_patterns && not global.item_meta.is_local
      then Some global.item_meta.name
      else None
    in
    extract_comment_with_span ctx fmt
      [ "[" ^ name_to_string ctx global.item_meta.name ^ "]" ]
      name ~public:global.item_meta.attr_info.public global.span
  in
  (* Globals are extracted as irreducible definitions: the proof unfolds them *)
  extract_decl_deep ctx fmt ~id:(GlobalId global.def_id) ~def_name ~unfold:true
    ~comment body

(** The deep term of an instance of a function of the crate (see
    {!fun_instance}): its body at the arguments, with the denotation theorem
    which states that it denotes the function applied to the arguments *)
let extract_instance_deep (ctx : extraction_ctx) (fmt : F.formatter)
    (inst : fun_instance) (decl : fun_decl) (body : fun_body) : unit =
  let span = decl.item_meta.span in
  let _, fresh = FVarId.fresh_stateful_generator () in
  let _, body = open_all_fun_body fresh span body in
  let body =
    {
      body with
      inputs =
        List.map (tpat_replace_ignored_vars_with_free_vars fresh) body.inputs;
    }
  in
  let input_vars =
    List.map (fun p -> fst ([%add_loc] as_pat_open span p)) body.inputs
  in
  let tenv = mk_deep_tyenv empty_generic_params true in
  let print_body (fmt : F.formatter) : unit =
    let ctx_b, env = bind_vars span ctx [] input_vars in
    F.pp_open_hovbox fmt ctx.indent_incr;
    if texpr_num_lets body.body > deep_max_lets then
      extract_deep_escape span ctx_b tenv env fmt inst.inst_output body.body
    else
      extract_deep_texpr span ctx_b tenv fresh env fmt
        ~expected:inst.inst_output body.body;
    F.pp_close_box fmt ()
  in
  (* First pass: the type environment, and the failures *)
  let input_tys = List.map (deep_ty_def span ctx tenv) inst.inst_inputs in
  let output_ty = deep_ty_def span ctx tenv inst.inst_output in
  let null_fmt = null_formatter () in
  print_body null_fmt;
  F.pp_print_flush null_fmt ();
  let deep_name = inst.inst_name ^ ".deep" in
  (*
   * The deep term
   *)
  F.pp_print_break fmt 0 0;
  extract_fun_comment ctx fmt decl;
  F.pp_print_space fmt ();
  F.pp_open_vbox fmt ctx.indent_incr;
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt ("def " ^ deep_name ^ " :");
  F.pp_print_space fmt ();
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt
    (deep_prefix ^ "Expr " ^ type_name_enum ^ " " ^ fun_name_enum ^ " "
   ^ global_name_enum);
  F.pp_print_space fmt ();
  extract_deep_tyenv span ctx fmt tenv;
  F.pp_print_space fmt ();
  F.pp_print_string fmt ("[" ^ String.concat ", " input_tys ^ "]");
  F.pp_print_space fmt ();
  F.pp_print_string fmt output_ty;
  F.pp_close_box fmt ();
  F.pp_print_space fmt ();
  F.pp_print_string fmt ":=";
  F.pp_close_box fmt ();
  F.pp_print_space fmt ();
  print_body fmt;
  F.pp_close_box fmt ();
  F.pp_print_break fmt 0 0;
  (*
   * The theorem: [f inst x y = Aeneas.Deep.Expr.denote NAME.deep (x ::ₑ y ::ₑ Aeneas.Deep.Env.nil)]
   *)
  let ctx_v, names = ctx_add_vars span input_vars ctx in
  let head =
    {
      e =
        Qualif
          {
            id = FunOrOp (Fun (FromLlbc (FunId inst.inst_fid, inst.inst_lp)));
            generics = inst.inst_generics;
          };
      ty = mk_arrows inst.inst_inputs inst.inst_output;
    }
  in
  let shallow =
    [%add_loc] mk_apps span head (List.map mk_texpr_from_fvar input_vars)
  in
  F.pp_print_break fmt 0 0;
  F.pp_open_vbox fmt ctx.indent_incr;
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt ("theorem " ^ inst.inst_name ^ ".deep_eq");
  List.iter2
    (fun name (v : fvar) ->
      F.pp_print_space fmt ();
      F.pp_print_string fmt ("(" ^ name ^ " : ");
      extract_ty span ctx_v fmt TypeDeclId.TreeSet.empty ~inside:false v.ty;
      F.pp_print_string fmt ")")
    names input_vars;
  F.pp_print_space fmt ();
  F.pp_print_string fmt ":";
  F.pp_close_box fmt ();
  F.pp_print_space fmt ();
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_open_hovbox fmt ctx.indent_incr;
  extract_texpr span ctx_v fmt ~inside:false ~inside_do:false shallow;
  F.pp_close_box fmt ();
  F.pp_print_space fmt ();
  F.pp_print_string fmt "=";
  F.pp_print_space fmt ();
  F.pp_open_hovbox fmt ctx.indent_incr;
  F.pp_print_string fmt (deep_prefix ^ "Expr.denote");
  F.pp_print_space fmt ();
  F.pp_print_string fmt ("(" ^ deep_name ^ ")");
  F.pp_print_space fmt ();
  F.pp_print_string fmt "(";
  List.iter (fun name -> F.pp_print_string fmt (name ^ " ::ₑ ")) names;
  F.pp_print_string fmt (deep_prefix ^ "Env.nil)");
  F.pp_close_box fmt ();
  F.pp_close_box fmt ();
  F.pp_print_space fmt ();
  F.pp_print_string fmt ":= by deep_rfl";
  F.pp_close_box fmt ();
  F.pp_print_break fmt 0 0

(** The deep terms of the instances of the functions of the crate, after the
    deep terms of the crate. An instance of a recursive function, or whose name
    is not an identifier once the arguments are appended (a quoted last
    component), has no deep term: it is a function without a body of the
    closed world. *)
let extract_instances_deep (ctx : extraction_ctx) (fmt : F.formatter) : unit =
  let rec_funs =
    List.fold_left
      (fun acc (g : LlbcAst.declaration_group) ->
        match g with
        | FunGroup (RecGroup ids) -> ids @ acc
        | _ -> acc)
      []
      (Option.value ctx.crate.declarations ~default:[])
  in
  let insts =
    List.filter_map
      (fun (inst : fun_instance) ->
        match
          (inst.inst_body, fun_decl_of_loop ctx inst.inst_fid inst.inst_lp)
        with
        | Some body, Some decl
          when (not (List.mem inst.inst_fid rec_funs))
               && not
                    (String.ends_with ~suffix:"\xc2\xbb"
                       (ctx_get_local_function decl.item_meta.span
                          inst.inst_fid inst.inst_lp ctx)) -> (
            (* A dry run: an instance which the printer can not print is left
               out *)
            try
              let null_fmt = null_formatter () in
              extract_instance_deep ctx null_fmt inst decl body;
              F.pp_print_flush null_fmt ();
              Some (inst, decl, body)
            with Errors.CFailure _ -> None)
        | _ -> None)
      !fun_instances_order
  in
  if insts <> [] then (
    F.pp_print_break fmt 0 0;
    F.pp_print_string fmt
      "/-! ### The instances of the functions with trait clauses -/";
    F.pp_print_break fmt 0 0;
    List.iter
      (fun (inst, decl, body) -> extract_instance_deep ctx fmt inst decl body)
      insts)
