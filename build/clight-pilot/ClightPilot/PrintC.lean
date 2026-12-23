import CompCert4Lean.Cfrontend.Clight

/-! # Clight as C text (trusted, for running and reading)

A printer of a Clight program as a C translation unit, for the programs the generator of phase K
produces (`PLAN-compiler.md`): scalar and pointer types, structures by name, the statements of
Clight with `Sloop body Sskip` as `while (1)`, the builtins `malloc`, `free` and `memcpy` as the
calls of the C library. It is not verified: the verified route is compcert4lean's pipeline on
the AST (`Spike.lean`); the text is for `clang` on this machine and for reading the output. The
idents are printed `g<n>` (globals) and `t<n>` (temporaries), or by the name table given. -/

namespace ClightPilot.PrintC

open CompCert4Lean
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Cfrontend
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Lib.Integers

/-- The names of the idents (globals and temporaries), a default when none is given -/
structure Names where
  global : ident → Option String := fun _ => none
  temp : ident → Option String := fun _ => none

def pos (i : ident) : String := toString (posToNat i)

def gname (ns : Names) (i : ident) : String := (ns.global i).getD s!"g{pos i}"
def tname (ns : Names) (i : ident) : String := (ns.temp i).getD s!"t{pos i}"

def zstr (z : Z) : String := toString (intOfZ z)

/-- A Coq string as a Lean string -/
def rocqStr : Foundation.RocqString.Rocq.Coq.Strings.String.string → String
  | .EmptyString => ""
  | .String c rest => String.singleton (Char.ofNat c.toNat) ++ rocqStr rest

/-- A Lean string as a Coq string (ASCII) -/
def rocqOfString (s : String) : Foundation.RocqString.Rocq.Coq.Strings.String.string :=
  s.toList.foldr (fun c acc => .String c.toNat.toUInt8 acc) .EmptyString

/-- An error message of the compiler as text -/
def errText : List Common.Errors.errcode → String
  | [] => ""
  | .MSG s :: r => rocqStr s ++ errText r
  | .CTX p :: r => s!"<{posToNat p}>" ++ errText r
  | .POS p :: r => s!"@{posToNat p}" ++ errText r

/-- The C type of a type, as a specifier (no declarator: a function type is a pointer to it) -/
partial def cty : type → String
  | .Tvoid => "void"
  | .Tint .I8 .Signed _ => "int8_t"
  | .Tint .I8 .Unsigned _ => "uint8_t"
  | .Tint .I16 .Signed _ => "int16_t"
  | .Tint .I16 .Unsigned _ => "uint16_t"
  | .Tint .I32 .Signed _ => "int32_t"
  | .Tint .I32 .Unsigned _ => "uint32_t"
  | .Tint .IBool _ _ => "_Bool"
  | .Tlong .Signed _ => "int64_t"
  | .Tlong .Unsigned _ => "uint64_t"
  | .Tfloat .F32 _ => "float"
  | .Tfloat .F64 _ => "double"
  | .Tpointer t _ => cty t ++ "*"
  | .Tarray t _ _ => cty t ++ "*"
  | .Tfunction _ _ _ => "void*"
  | .Tstruct i _ => s!"struct s{pos i}"
  | .Tunion i _ => s!"union u{pos i}"

/-- A declaration `T x` (an array with its length) -/
def decl (ty : type) (x : String) : String :=
  match ty with
  | .Tarray t n _ => s!"{cty t} {x}[{zstr n}]"
  | _ => s!"{cty ty} {x}"

def unop : unary_operation → String
  | .Onotbool => "!"
  | .Onotint => "~"
  | .Oneg => "-"
  | .Oabsfloat => "__builtin_fabs"

def binop : binary_operation → String
  | .Oadd => "+" | .Osub => "-" | .Omul => "*" | .Odiv => "/" | .Omod => "%"
  | .Oand => "&" | .Oor => "|" | .Oxor => "^" | .Oshl => "<<" | .Oshr => ">>"
  | .Oeq => "==" | .One => "!=" | .Olt => "<" | .Ogt => ">" | .Ole => "<=" | .Oge => ">="

/-- An integer literal with its suffix -/
def intLit (z : Z) (ty : type) : String :=
  match ty with
  | .Tlong .Unsigned _ => s!"UINT64_C({zstr z})"
  | .Tlong .Signed _ => s!"INT64_C({zstr z})"
  | .Tint _ .Unsigned _ => s!"{zstr z}u"
  | _ => zstr z

partial def expr (ns : Names) : Clight.expr → String
  | .Econst_int i ty => intLit (CompCert4Lean.Lib.Integers.Int.unsigned i) ty
  | .Econst_long i ty => intLit (CompCert4Lean.Lib.Integers.Int64.unsigned i) ty
  | .Econst_float _ _ | .Econst_single _ _ => "0.0 /* float */"
  | .Evar i _ => gname ns i
  | .Etempvar i _ => tname ns i
  | .Ederef a _ => s!"(*{expr ns a})"
  | .Eaddrof a _ => s!"(&{expr ns a})"
  | .Eunop op a _ => s!"({unop op}{expr ns a})"
  | .Ebinop op a b ty => s!"(({cty ty})({expr ns a} {binop op} {expr ns b}))"
  | .Ecast a ty => s!"(({cty ty}){expr ns a})"
  | .Efield a f _ => s!"({expr ns a}.f{pos f})"
  | .Esizeof t _ => s!"sizeof({cty t})"
  | .Ealignof t _ => s!"_Alignof({cty t})"

def builtin : external_function → Option String
  | .EF_malloc => some "malloc"
  | .EF_free => some "free"
  | .EF_memcpy _ _ => some "memcpy"
  | .EF_external n _ => some (rocqStr n)
  | .EF_builtin n _ => some (rocqStr n)
  | _ => none

mutual
  partial def stmt (ns : Names) (ind : String) : statement → List String
    | .Sskip => []
    | .Sassign l r => [s!"{ind}{expr ns l} = {expr ns r};"]
    | .Sset x e => [s!"{ind}{tname ns x} = {expr ns e};"]
    | .Scall r f args =>
      let c := s!"{expr ns f}({", ".intercalate (args.map (expr ns))})"
      [ind ++ (match r with | some x => s!"{tname ns x} = {c};" | none => s!"{c};")]
    | .Sbuiltin r ef _ args =>
      let f := (builtin ef).getD "__builtin_unknown"
      let c := s!"{f}({", ".intercalate (args.map (expr ns))})"
      [ind ++ (match r with | some x => s!"{tname ns x} = {c};" | none => s!"{c};")]
    | .Ssequence s u => stmt ns ind s ++ stmt ns ind u
    | .Sifthenelse c s u =>
      [s!"{ind}if ({expr ns c}) \{"] ++ stmt ns (ind ++ "  ") s ++
        (match u with
          | .Sskip => [s!"{ind}}"]
          | _ => [s!"{ind}} else \{"] ++ stmt ns (ind ++ "  ") u ++ [s!"{ind}}"])
    | .Sloop body .Sskip => [s!"{ind}while (1) \{"] ++ stmt ns (ind ++ "  ") body ++ [s!"{ind}}"]
    | .Sloop body iter =>
      -- `continue` must run `iter`: the body in an inner block whose `continue` is a `goto`
      [s!"{ind}for (;;) \{"] ++ stmt ns (ind ++ "  ") body ++ [s!"{ind}  /* iter */"] ++
        stmt ns (ind ++ "  ") iter ++ [s!"{ind}}"]
    | .Sbreak => [s!"{ind}break;"]
    | .Scontinue => [s!"{ind}continue;"]
    | .Sreturn none => [s!"{ind}return;"]
    | .Sreturn (some e) => [s!"{ind}return {expr ns e};"]
    | .Sswitch e cases => [s!"{ind}switch ({expr ns e}) \{"] ++ labeled ns (ind ++ "  ") cases ++ [s!"{ind}}"]
    | .Slabel l s => [s!"{ind}L{pos l}:"] ++ stmt ns ind s
    | .Sgoto l => [s!"{ind}goto L{pos l};"]
  partial def labeled (ns : Names) (ind : String) : labeled_statements → List String
    | .LSnil => []
    | .LScons none s rest => [s!"{ind}default:"] ++ stmt ns (ind ++ "  ") s ++ labeled ns ind rest
    | .LScons (some n) s rest => [s!"{ind}case {zstr n}:"] ++ stmt ns (ind ++ "  ") s ++ labeled ns ind rest
end

/-- The prototype of a function -/
def protoText (ns : Names) (name : ident) (f : Clight.function) : String :=
  let ps := if f.fn_params.isEmpty then "void" else
    ", ".intercalate (f.fn_params.map fun (x, ty) => decl ty (tname ns x))
  s!"{cty f.fn_return} {gname ns name}({ps})"

/-- A function: its temporaries declared first -/
def fnText (ns : Names) (name : ident) (f : Clight.function) : String :=
  let temps := (f.fn_temps ++ f.fn_vars).map fun (x, ty) => s!"  {decl ty (tname ns x)};"
  "\n".intercalate ([protoText ns name f ++ " {"] ++ temps ++ stmt ns "  " f.fn_body ++ ["}"])

def extDecl (ns : Names) (name : ident) (args : List type) (res : type) : String :=
  let ps := if args.isEmpty then "void" else ", ".intercalate (args.map cty)
  s!"{cty res} {gname ns name}({ps});"

/-- The stub of a callee without a body: `abort()` -/
def extStub (ns : Names) (name : ident) (args : List type) (res : type) : String :=
  let ps := if args.isEmpty then "void" else
    ", ".intercalate (args.mapIdx fun i t => s!"{cty t} p{i}")
  s!"{cty res} {gname ns name}({ps}) \{ abort(); }"

/-- An external the headers declare: the builtins of the C library, `abort`, and CompCert's
runtime helpers -/
def fromHeaders : external_function → Bool
  | .EF_malloc | .EF_free | .EF_memcpy _ _ | .EF_runtime _ _ => true
  | .EF_external n _ => rocqStr n == "abort"
  | _ => false

/-- The definition of a composite: `struct s<id> { members };` (a union likewise) -/
def compText : composite_definition → String
  | .Composite id su ms _ =>
    let kw := match su with | .Struct => "struct" | .Union => "union"
    let m : member → String
      | .Member_plain f t => decl t s!"f{pos f}" ++ ";"
      | .Member_bitfield f _ _ _ _ _ => s!"/* bitfield f{pos f} */"
    s!"{kw} {if kw == "struct" then "s" else "u"}{pos id} \{ {" ".intercalate (ms.map m)} };"

/-- The translation unit: the headers, the prototypes, the globals, the functions -/
def progText (ns : Names) (p : Clight.program) : String :=
  -- the builtins of the C library and CompCert's runtime helpers come from the headers
  let protos := p.prog_defs.filterMap fun (i, d) =>
    match d with
    | .Gfun (.Internal f) => some (protoText ns i f ++ ";")
    | .Gfun (.External ef args res _) => if fromHeaders ef then none else some (extDecl ns i args res)
    | .Gvar _ => none
  let fns := p.prog_defs.filterMap fun (i, d) =>
    match d with
    | .Gfun (.Internal f) => some (fnText ns i f)
    -- a callee without a body (the generator declares it): never called on the runs the
    -- checks are about, a stub for the linker
    | .Gfun (.External ef args res _) =>
      if fromHeaders ef then none
      else some (extStub ns i args res)
    | .Gvar _ => none
  "\n".intercalate (["#include <stdint.h>", "#include <stdlib.h>", "#include <string.h>", ""] ++
    p.prog_types.map compText ++ [""] ++ protos ++ [""] ++ fns) ++ "\n"

end ClightPilot.PrintC
