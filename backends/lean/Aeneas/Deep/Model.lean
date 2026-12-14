module
public import Lean
public import Aeneas.Deep.Basic
public section

/-! # Deep terms from Lean models

The printer of the deep terms (`aeneas -deep`) sees the crate it translates. What is outside
of it (the types and functions of other crates, which the user gives a Lean model of; the
models of the standard library) it knows by name only: an external type is opaque, and a call
to a function with trait clauses is a shallow leaf (`Expr.leaf`), which the compiler does not
compile. The elaborators of this file read the Lean models at the elaboration of the
generated file, and are what the printer emits at these places:

- `deep_model_ty% T fallback`, the descriptor of an external type without parameters: when
  its Lean model `T` is a definition of a described type (`def subtle.Choice : Type := U8`, as
  Aeneas translates a tuple struct with one field), the descriptor of that type, so that a
  value of the type is a value of its model for the compiler too; `fallback` (the opaque type
  of the crate's enumeration) otherwise.
- `deep_model_variants% T`, `deep_model_elim% T` and the command `deep_model_instances% N R T`,
  the description of an external type whose Lean model `T` is an inductive type (a structure
  with named fields, `subtle.CtOption`): its variants, its eliminator and the instances of its
  constructors and projectors, as the printer writes them for the types of the crate; nothing
  otherwise (the type is opaque).
- `deep_unfold% tag ty f [args] inst?`, a call to a function with trait clauses at trait
  instances: when the Lean model of the function is a definition which unfolds, at these
  instances, to calls to functions of the closed world sequenced by `bind` (the default
  methods and the blanket implementations of a trait: `Into::into` at an instance of `From`,
  `subtle`'s `conditional_negate`), the deep term of the unfolded definition, the calls being
  calls of the closed world; otherwise the call of `inst`, the entry the printer gives the
  closed world for an opaque function at these instances (which has no definition to unfold;
  its body, if any, is a model the user gives as a deep term of that name); otherwise the leaf
  `(.app … (.app (.leaf tag ty f) arg₁) … argₙ)`.

Neither is trusted: the result is a deep term like any other, and the denotation theorem of
the function it belongs to (`deep_eq`, checked by the kernel) states that it denotes the
shallow code, whose definitions the kernel unfolds as the elaborator did. -/

namespace Aeneas.Deep

open Lean Meta Elab Term

/-! ## The descriptors of the external types -/

/-- The descriptor of a Lean type, as syntax, when it is a scalar or boolean type -/
meta def modelTy? (e : Lean.Expr) : MetaM (Option Term) := do
  let e ← whnfR e
  match_expr e with
  | Aeneas.Std.UScalar ty =>
    let .const n _ ← whnfR ty | return none
    return some (← `(Aeneas.Deep.Ty.scalar (Aeneas.Deep.ScalarTy.u $(mkIdent n))))
  | Aeneas.Std.IScalar ty =>
    let .const n _ ← whnfR ty | return none
    return some (← `(Aeneas.Deep.Ty.scalar (Aeneas.Deep.ScalarTy.i $(mkIdent n))))
  | Bool => return some (← `(Aeneas.Deep.Ty.bool))
  | _ => return none

/-- The descriptor of an external type without parameters: the descriptor of its Lean model
`c` when it is a definition of a described type, `fallback` otherwise -/
elab "deep_model_ty% " c:ident fallback:term:max : term <= expected => do
  let model? : TermElabM (Option Term) := do
    try
      let n ← realizeGlobalConstNoOverload c
      match ← getConstInfo n with
      | .defnInfo d => if d.type.isSort then modelTy? d.value else pure none
      | _ => pure none
    catch _ => pure none
  match ← model? with
  | some t => elabTerm t expected
  | none => elabTerm fallback expected

/-! ## The variants of the external types

An external type with a Lean model which is an inductive type (a structure, for a Rust
structure with named fields: `structure subtle.CtOption (T : Type) where value : T; is_some :
subtle.Choice`) is described like a type of the crate, from the model: its variants (the
descriptors of the fields of every constructor), its eliminator, and the instances of its
constructors and projectors. The printer emits the three elaborators below for every opaque
type of the crate's enumeration; when the model is not such a type (an axiom, a definition, a
type with fields the elaborator does not describe), the type has no variants, no eliminator
and no instances, as an opaque type. -/

/-- The descriptor of the type of a field of a Lean model, as syntax: a parameter of the type
(`Ty.var`), a scalar or a boolean, up to the definitions of types (`subtle.Choice`) -/
meta partial def modelFieldTy? (params : Array Lean.Expr) (e : Lean.Expr) : MetaM (Option Term) := do
  let e ← whnfR e
  if let some i := params.findIdx? (· == e) then
    return some (← `(Aeneas.Deep.Ty.var $(quote i)))
  if let some t ← modelTy? e then return some t
  match ← unfoldDefinition? e with
  | some e' => modelFieldTy? params e'
  | none => return none

/-- The variants of the Lean model `n` of an external type: when it is an inductive type
without indices, not recursive, whose parameters are types and whose fields have described
types (`modelFieldTy?`), its constructors with the descriptors of their fields -/
meta def modelVariants? (n : Name) : MetaM (Option (Array (Name × Array Term))) := do
  let .inductInfo ind ← getConstInfo n | return none
  if ind.numIndices != 0 || ind.isRec || ind.isNested || ind.ctors.isEmpty then return none
  let mut res := #[]
  for ctor in ind.ctors do
    let cinfo ← getConstInfoCtor ctor
    let fields? ← forallTelescope cinfo.type fun xs _ => do
      let params := xs.extract 0 ind.numParams
      for p in params do
        unless (← whnfR (← inferType p)) == mkSort Level.one do return none
      let mut fields := #[]
      for x in xs.extract ind.numParams xs.size do
        let some t ← modelFieldTy? params (← inferType x) | return none
        fields := fields.push t
      return some fields
    let some fields := fields? | return none
    res := res.push (ctor, fields)
  return some res

/-- The variants of the Lean model named by `c`, if it is found and described -/
meta def modelVariantsOf? (c : Ident) : TermElabM (Option (Name × Array (Name × Array Term))) := do
  try
    let n ← realizeGlobalConstNoOverload c
    return (← modelVariants? n).map (n, ·)
  catch _ => return none

/-- The application of the eliminator of the model `n` to the scrutinee `x` and to the
components of the alternatives `alts` (one per variant), as syntax -/
meta def modelCasesOn (n : Name) (numVariants : Nat) (x alts : Term) : MacroM Term := do
  let mut args := #[]
  let mut rest := alts
  for _ in [0:numVariants] do
    args := args.push (← `(Prod.fst $rest))
    rest ← `(Prod.snd $rest)
  `($(mkCIdent (n ++ `casesOn)) $x $args*)

/-- The variants of an external type (the entry of `TypeNames.variants`): the descriptors of
the fields of the constructors of its Lean model `c` when it is an inductive type the
elaborator describes, no variant otherwise -/
elab "deep_model_variants% " c:ident : term <= expected => do
  match ← modelVariantsOf? c with
  | some (_, vs) =>
    let ls ← vs.mapM fun (_, fs) => `([$fs,*])
    elabTerm (← `([$ls,*])) expected
  | none => elabTerm (← `([])) expected

/-- The eliminator of an external type (the entry of `TypeNames.elim?`): the `casesOn` of its
Lean model `c` when the type has variants (`deep_model_variants%`), none otherwise -/
elab "deep_model_elim% " c:ident : term <= expected => do
  match ← modelVariantsOf? c with
  | some (n, vs) =>
    let body ← liftMacroM <| modelCasesOn n vs.size (← `(x)) (← `(alts))
    elabTerm (← `(some (fun x alts => $body))) expected
  | none => elabTerm (← `(none)) expected

open Command in
/-- The instances of an external type `T` of the enumeration `N` with variants
(`deep_model_variants%`), from its Lean model `c`: its eliminator, its constructors, and the
projectors of its fields when the model is a structure. Nothing when the type has no
variants. -/
elab "deep_model_instances% " N:term:max T:term:max c:ident : command => do
  let some (n, vs) ← liftTermElabM (modelVariantsOf? c) | return
  let cases ← liftMacroM <| modelCasesOn n vs.size (← `(x)) (← `(alts))
  elabCommand (← `(instance : Aeneas.Deep.ElimFn $N $T := { elim := fun _ => fun x alts => $cases }))
  for (ctor, fields) in vs, v in [0:vs.size] do
    let as : Array Ident := (Array.range fields.size).map fun i => mkIdent (Name.mkSimple s!"a{i}")
    let body ← if as.isEmpty then `($(mkCIdent ctor)) else `(fun $as* => $(mkCIdent ctor) $as*)
    elabCommand (← `(instance : Aeneas.Deep.CtorFn $N $T $(quote v) := { ctor := fun _ => $body }))
  if isStructure (← getEnv) n then
    let projs := getStructureFields (← getEnv) n
    for f in projs, i in [0:projs.size] do
      elabCommand (← `(instance : Aeneas.Deep.ProjFn $N $T $(quote i) :=
        { proj := fun _ => fun x => $(mkCIdent (n ++ f)) x }))

/-! ## The calls unfolded to their Lean models -/

/-- A Lean name as a constructor of a generated enumeration, as `name_ctor` in
`ExtractDeep.ml`: the bytes which are not identifier characters become `_` -/
meta def ctorOfLeanName (s : String) : String :=
  String.join <| s.toUTF8.toList.map fun b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '_' || c == '\'' then c.toString else "_"

/-- The context of an unfolding: the enumeration `F` of the functions of the crate, with its
table; the parameters of the shallow function with the deep arguments they stand for (as
syntax: a variable, shifted under the binders of the unfolded term, or a closed literal) -/
structure UnfoldCtx where
  N : Lean.Expr
  F : Lean.Expr
  Fn : Name
  funInst : Lean.Expr
  params : Array (FVarId × Term)

/-- The monadic operations of the shallow code: not unfolded -/
meta def isMonadOp (n : Name) : Bool :=
  n == ``Bind.bind || n == ``Pure.pure || n == ``Aeneas.Std.bind || n == ``Aeneas.Std.Result.ok ||
    n == ``Prod.mk

/-- The entry of a function in the table of the closed world, `⟨⟨inputs, output⟩, impl⟩`: the
descriptors of its inputs and of its output, and its implementation -/
meta def funEntry? (N F funInst : Lean.Expr) (ctor : Name) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let d ← whnfD (← mkAppOptM ``Aeneas.Deep.FunNames.defs #[F, N, none, funInst, mkConst ctor])
  unless d.isAppOf ``Aeneas.Deep.FunDef.mk && d.getAppNumArgs ≥ 2 do return none
  let dargs := d.getAppArgs
  let sig ← whnfD dargs[dargs.size - 2]!
  unless sig.isAppOf ``Aeneas.Deep.Sig.mk && sig.getAppNumArgs ≥ 2 do return none
  let sargs := sig.getAppArgs
  return some (sargs[sargs.size - 2]!, sargs[sargs.size - 1]!, dargs[dargs.size - 1]!)

/-- The function of the closed world whose implementation is the constant `n` (a function
without type parameters): its constructor, and the descriptors of its inputs and of its
output. The constructor is named after the Lean name of the function, relative to some
enclosing namespace (the crate's); the entry of the table is checked to be the constant. -/
meta def closedFun? (c : UnfoldCtx) (n : Name) : MetaM (Option (Name × Lean.Expr × Lean.Expr)) := do
  let env ← getEnv
  let comps := n.components
  for k in [0:comps.length] do
    let rel := (comps.drop k).foldl (init := Name.anonymous) fun acc x => acc ++ x
    let ctor := c.Fn ++ Name.mkSimple (ctorOfLeanName (rel.toString))
    if env.contains ctor then
      let some (inputs, output, impl) ← funEntry? c.N c.F c.funInst ctor | continue
      match impl with
      | .lam _ _ (.const n' _) _ => if n' == n then return some (ctor, inputs, output)
      | _ => pure ()
  return none

/-- Normalise the head of a shallow term: β, `let`, the projections of the trait instances
(structure values), and the definitions (the Lean models), up to the monadic operations and
the functions of the closed world -/
meta partial def headNorm (c : UnfoldCtx) (e : Lean.Expr) (fuel : Nat) : MetaM Lean.Expr := do
  let e := (← instantiateMVars e).headBeta
  match e with
  | .mdata _ e' => headNorm c e' fuel
  | .letE _ _ v b _ => headNorm c (b.instantiate1 v) fuel
  | _ =>
    let .const n _ := e.getAppFn | return e
    if fuel == 0 || isMonadOp n then return e
    if (← closedFun? c n).isSome then return e
    let args := e.getAppArgs
    -- a projection of a structure value: its field
    if let some info ← getProjectionFnInfo? n then
      if info.numParams < args.size then
        let s ← whnfD args[info.numParams]!
        if s.isAppOf info.ctorName && info.numParams + info.i < s.getAppNumArgs then
          let field := s.getAppArgs[info.numParams + info.i]!
          return ← headNorm c (mkAppN field (args.extract (info.numParams + 1) args.size)) (fuel - 1)
      return e
    -- a definition: its body
    match ← unfoldDefinition? e with
    | some e' => headNorm c e' (fuel - 1)
    | none => return e

/-- The deep variable of index `i` -/
meta def deepVar (i : Nat) : MetaM Term := do
  let mut v ← `(.zero)
  for _ in [0:i] do v ← `((.succ $v))
  `((.var $v))

/-- A deep argument under `k` more binders -/
meta def shiftArg (a : Term) (k : Nat) : MetaM Term := do
  match a with
  | `((.var $v)) =>
    let mut v := v
    for _ in [0:k] do v ← `((.succ $v))
    `((.var $v))
  | _ => pure a

/-- A pure shallow term as a deep term: a variable, a tuple of pure terms. `bound` are the
variables bound by the unfolded term, outermost first. -/
meta partial def reifyPure (c : UnfoldCtx) (bound : Array FVarId) (e : Lean.Expr) : MetaM Term := do
  let e := (← instantiateMVars e).consumeMData
  match e with
  | .fvar x =>
    if let some j := bound.idxOf? x then
      deepVar (bound.size - 1 - j)
    else if let some (_, a) := c.params.find? (·.1 == x) then
      shiftArg a bound.size
    else throwError "deep_unfold: unknown variable"
  | _ =>
    if e.isAppOfArity ``Prod.mk 4 then
      -- a tuple: the components of the right-nested pairs
      let rec comps (e : Lean.Expr) : List Lean.Expr :=
        if e.isAppOfArity ``Prod.mk 4 then e.getAppArgs[2]! :: comps e.getAppArgs[3]! else [e]
      let mut es ← `(.nil)
      for x in (comps e).reverse do
        es ← `((.cons $(← reifyPure c bound x) $es))
      `((.tuple $es))
    else throwError "deep_unfold: not a pure term{indentExpr e}"

/-- A monadic shallow term as a deep term: `bind`s, `ok`, and calls to functions of the
closed world, the definitions in between unfolded -/
meta partial def reifyM (c : UnfoldCtx) (bound : Array FVarId) (e : Lean.Expr) : TermElabM Term := do
  let e ← headNorm c e 16
  let fn := e.getAppFn
  let args := e.getAppArgs
  let bind (m k : Lean.Expr) : TermElabM Term := do
    let m' ← reifyM c bound m
    let α ← match ← whnf (← inferType k) with
      | .forallE _ α _ _ => pure α
      | _ => throwError "deep_unfold: not a continuation"
    withLocalDeclD `x α fun x => do
      let k' ← reifyM c (bound.push x.fvarId!) (mkApp k x)
      `((.bind $m' .var $k'))
  match fn with
  | .const n _ =>
    if n == ``Bind.bind && args.size == 6 then bind args[4]! args[5]!
    else if n == ``Aeneas.Std.bind && args.size == 4 then bind args[2]! args[3]!
    else if n == ``Pure.pure && args.size == 4 then `((.ok $(← reifyPure c bound args[3]!)))
    else if n == ``Aeneas.Std.Result.ok && args.size == 2 then `((.ok $(← reifyPure c bound args[1]!)))
    else
      let some (ctor, inputs, output) ← closedFun? c n
        | throwError "deep_unfold: not a function of the closed world: {n}"
      let mut es ← `(.nil)
      for a in args.reverse do
        es ← `((.cons $(← reifyPure c bound a) $es))
      `((.call (.crate $(mkIdent ctor)) [] [] $(← exprToSyntax inputs) $(← exprToSyntax output) rfl rfl $es))
  | _ => throwError "deep_unfold: not a call{indentExpr e}"

/-- A call to a function with trait clauses at trait instances, `f` being the shallow function
of the arguments (`fun x y => (g inst x y : T)`):

- the deep term of its Lean model unfolded at the instances, when it is made of calls to the
  closed world;
- otherwise, when the printer gives the instance `inst` of the closed world for the call (an
  opaque function at these instances: no definition to unfold, an entry of the table of its
  own), the call of that instance;
- otherwise the leaf `(.app (.app (.leaf tag ty f) arg₁) arg₂)`. -/
elab "deep_unfold% " tag:term:max ty:term:max f:term:max "[" args:term,* "]" inst:(ident)? : term <= expected => do
  let args := args.getElems
  let leaf : TermElabM Lean.Expr := do
    let mut e ← `((.leaf $tag $ty $f))
    for a in args do e ← `((.app $e $a))
    elabTerm e expected
  let ety ← whnfR (← instantiateMVars expected)
  let eargs := ety.getAppArgs
  unless ety.isAppOf ``Aeneas.Deep.Expr && eargs.size == 9 do return ← leaf
  let (N, F) := (eargs[0]!, eargs[1]!)
  let some Fn := F.constName? | return ← leaf
  -- the unfolding: the deep arguments must be variables or closed literals (they are
  -- duplicated and shifted)
  let argOk (a : Term) : Bool :=
    match a with
    | `((.var $_)) | `((.uscalarLit $_ $_ $_)) | `((.iscalarLit $_ $_ $_)) | `((.boolLit $_)) | `(.unitLit) => true
    | _ => false
  let unfolded? : TermElabM (Option Lean.Expr) := do
    unless args.all argOk do return none
    let s ← saveState
    try
      let funInst ← synthInstance (← mkAppOptM ``Aeneas.Deep.FunNames #[F, N, none])
      let fe ← withSynthesize (elabTerm f none)
      let fe ← instantiateMVars fe
      let stx ← lambdaTelescope fe fun xs body => do
        unless xs.size == args.size do throwError "deep_unfold: partial application"
        let c : UnfoldCtx := { N, F, Fn, funInst, params := (xs.map (·.fvarId!)).zip args }
        reifyM c #[] body
      some <$> (withoutErrToSorry <| withSynthesize (elabTermEnsuringType stx expected))
    catch _ =>
      s.restore
      return none
  if let some e ← unfolded? then return e
  -- the instance of the closed world
  let instCall? : TermElabM (Option Lean.Expr) := do
    let some c := inst | return none
    let s ← saveState
    try
      let funInst ← synthInstance (← mkAppOptM ``Aeneas.Deep.FunNames #[F, N, none])
      let ctor ← realizeGlobalConstNoOverload c
      let some (inputs, output, _) ← funEntry? N F funInst ctor | return none
      let mut es ← `(.nil)
      for a in args.reverse do es ← `((.cons $a $es))
      let stx ← `((.call (.crate $c) [] [] $(← exprToSyntax inputs) $(← exprToSyntax output) rfl rfl $es))
      some <$> (withoutErrToSorry <| withSynthesize (elabTermEnsuringType stx expected))
    catch _ =>
      s.restore
      return none
  if let some e ← instCall? then return e
  leaf

end Aeneas.Deep
