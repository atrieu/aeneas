import CompCert4Lean.Driver.ClightCompiler
import CompCert4Lean.Cfrontend.ClightOk
import CompCert4Lean.Cfrontend.ClightTy
import CompCert4Lean.Prototype.Services
import CompCert4Lean.Prototype.Codecs
import CompCert4Lean.Allocator.Allocator
import ClightPilot.PrintC

/-! # Stage 0 of phase K: the spike

A Clight program written by hand, in the *semantics2* form the generator of stage 1 will
produce (the scalars as temporaries, no `fn_vars`), the shape of modinv's `mul_mod`,
`pow_mod` and `inv_mod` on 64-bit words (the limbs left out: this is about the plumbing), and a
`main` returning `0` when two samples of `Modinv/EndToEnd.lean` hold (`mul_mod 3 1431655764 = 1`,
`inv_mod 3 = 1431655764`). It goes through compcert4lean's pipeline from Clight to x86-64 Asm
(`transf_clight2_program`, the one `transf_clight2_program_correct` is about) by `#eval`, through
the checks `ClightOk.programOk` and `ClightTy.programTy`, and its Asm is encoded as the JSON the
OCaml bridge prints (`enc_AProgram`). -/

namespace ClightPilot.Spike

open CompCert4Lean
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Cfrontend
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Lib.Integers

/-! ## Idents, types, literals -/

/-- The ident `n` (a positive) -/
def id (n : Nat) : ident := PArith.BinPos.Pos.of_nat n

/-- `unsigned long long` -/
def tulong : type := .Tlong .Unsigned noattr
/-- `int` -/
def tint : type := type_int32s

/-- A `u64` literal -/
def ul (n : Nat) : expr := .Econst_long (CompCert4Lean.Lib.Integers.Int64.repr (zOfInt n)) tulong
/-- An `int` literal -/
def il (n : Nat) : expr := .Econst_int (CompCert4Lean.Lib.Integers.Int.repr (zOfInt n)) tint

/-- A temporary of type `u64` -/
def t (n : Nat) : expr := .Etempvar (id n) tulong

/-- A binary operation on `u64` -/
def bin (op : binary_operation) (a b : expr) : expr := .Ebinop op a b tulong
/-- A comparison (of type `int`) -/
def cmp (op : binary_operation) (a b : expr) : expr := .Ebinop op a b tint

/-- The type of a function on `u64`s -/
def fty (n : Nat) (ret : type := tulong) : type := .Tfunction (List.replicate n tulong) ret cc_default

/-- The call `r := f(args)` of a function of `n` parameters -/
def call (r : Nat) (f : Nat) (n : Nat) (args : List expr) : statement :=
  .Scall (some (id r)) (.Evar (id f) (fty n)) args

def seqs : List statement → statement
  | [] => .Sskip
  | [s] => s
  | s :: ss => .Ssequence s (seqs ss)

/-! ## The functions

The globals are `1 …`, the temporaries `10 …` (distinct from the parameters of their function). -/

def P_id := 1
def mul_mod_id := 2
def pow_mod_id := 3
def inv_mod_id := 4
def main_id := 5

/-- `u64 P(void) { return 4294967291; }` -/
def P_fn : function :=
  { fn_return := tulong, fn_callconv := cc_default, fn_params := [], fn_vars := [], fn_temps := [],
    fn_body := .Sreturn (some (ul 4294967291)) }

/-- `u64 mul_mod(u64 a, u64 b) { p = P(); t1 = a % p; t2 = b % p; t3 = t1 * t2; return t3 % p; }` -/
def mul_mod_fn : function :=
  { fn_return := tulong, fn_callconv := cc_default,
    fn_params := [(id 10, tulong), (id 11, tulong)], fn_vars := [],
    fn_temps := [(id 12, tulong), (id 13, tulong), (id 14, tulong), (id 15, tulong)],
    fn_body := seqs [
      call 12 P_id 0 [],
      .Sset (id 13) (bin .Omod (t 10) (t 12)),
      .Sset (id 14) (bin .Omod (t 11) (t 12)),
      .Sset (id 15) (bin .Omul (t 13) (t 14)),
      .Sreturn (some (bin .Omod (t 15) (t 12)))] }

/-- Square-and-multiply:
```
u64 pow_mod(u64 base, u64 exp) {
  p = P(); acc = 1; base = base % p;
  while (1) { if (exp == 0) break; if (exp & 1) acc = (acc * base) % p; base = (base * base) % p; exp = exp >> 1; }
  return acc;
}
``` -/
def pow_mod_fn : function :=
  { fn_return := tulong, fn_callconv := cc_default,
    fn_params := [(id 10, tulong), (id 11, tulong)], fn_vars := [],
    fn_temps := [(id 12, tulong), (id 13, tulong)],
    fn_body := seqs [
      call 12 P_id 0 [],
      .Sset (id 13) (ul 1),
      .Sset (id 10) (bin .Omod (t 10) (t 12)),
      .Sloop (seqs [
          .Sifthenelse (cmp .Oeq (t 11) (ul 0)) .Sbreak .Sskip,
          .Sifthenelse (cmp .One (bin .Oand (t 11) (ul 1)) (ul 0))
            (.Sset (id 13) (bin .Omod (bin .Omul (t 13) (t 10)) (t 12))) .Sskip,
          .Sset (id 10) (bin .Omod (bin .Omul (t 10) (t 10)) (t 12)),
          .Sset (id 11) (bin .Oshr (t 11) (ul 1))])
        .Sskip,
      .Sreturn (some (t 13))] }

/-- `u64 inv_mod(u64 a) { p = P(); e = p - 2; r = pow_mod(a, e); return r; }` -/
def inv_mod_fn : function :=
  { fn_return := tulong, fn_callconv := cc_default,
    fn_params := [(id 10, tulong)], fn_vars := [],
    fn_temps := [(id 12, tulong), (id 13, tulong), (id 14, tulong)],
    fn_body := seqs [
      call 12 P_id 0 [],
      .Sset (id 13) (bin .Osub (t 12) (ul 2)),
      call 14 pow_mod_id 2 [t 10, t 13],
      .Sreturn (some (t 14))] }


/-! ## The runtime helpers

CompCert's instruction selection (`Selection.get_helpers`, through `SplitLong`) requires every
program to declare the 15 runtime helpers of the 64-bit operations as `EF_runtime` externals,
by name and signature, whether it uses them or not; CompCert's C frontend adds them to every
program, so the generator of stage 1 will too. `double`, `float`, `int`, `long` as their
signatures spell them (`Xfloat`, `Xsingle`, `Xint`, `Xlong`). -/

def tdouble : type := .Tfloat .F64 noattr
def tfloat : type := .Tfloat .F32 noattr
def tlong : type := .Tlong .Signed noattr

/-- A global definition of a Clight program -/
abbrev GDef := ident × globdef Clight.fundef type

/-- A helper: `name(args) : res` -/
def helper (k : Nat) (name : String) (args : List type) (res : type) : GDef :=
  (id k, .Gfun (.External (.EF_runtime (PrintC.rocqOfString name) (signature_of_type args res cc_default))
    args res cc_default))

def helpers : List GDef := [
  helper 20 "__compcert_i64_dtos" [tdouble] tlong,
  helper 21 "__compcert_i64_dtou" [tdouble] tlong,
  helper 22 "__compcert_i64_stod" [tlong] tdouble,
  helper 23 "__compcert_i64_utod" [tlong] tdouble,
  helper 24 "__compcert_i64_stof" [tlong] tfloat,
  helper 25 "__compcert_i64_utof" [tlong] tfloat,
  helper 26 "__compcert_i64_sdiv" [tlong, tlong] tlong,
  helper 27 "__compcert_i64_udiv" [tlong, tlong] tlong,
  helper 28 "__compcert_i64_smod" [tlong, tlong] tlong,
  helper 29 "__compcert_i64_umod" [tlong, tlong] tlong,
  helper 30 "__compcert_i64_shl" [tlong, tint] tlong,
  helper 31 "__compcert_i64_shr" [tlong, tint] tlong,
  helper 32 "__compcert_i64_sar" [tlong, tint] tlong,
  helper 33 "__compcert_i64_umulh" [tlong, tlong] tlong,
  helper 34 "__compcert_i64_smulh" [tlong, tlong] tlong]

/-! ## Arrays through `malloc`: the limbs of a word

`to_limbs` allocates four words and stores the 16-bit limbs of its argument, `of_limbs` reads
them back: the shape of the cells of phase K (a block per cell, allocated with `EF_malloc`,
never freed), the pointer arithmetic (`p + i` on a `u64*`, scaled by Clight) and the loads
and stores through it. -/

def to_limbs_id := 6
def of_limbs_id := 7
def malloc_id := 8

/-- `u64*` -/
def tptr : type := .Tpointer tulong noattr

/-- `malloc`, as CompCert's C frontend declares it (`EF_malloc`), here returning a `u64*` -/
def malloc_decl : GDef :=
  (id malloc_id, .Gfun (.External .EF_malloc [tulong] tptr cc_default))

/-- `p[i]` -/
def at_ (p i : expr) : expr := .Ederef (.Ebinop .Oadd p i tptr) tulong

/-- A temporary of type `u64*` -/
def tp (n : Nat) : expr := .Etempvar (id n) tptr

/-- `u64* to_limbs(u64 x) { p = malloc(32); i = 0; while (1) { if (i == 4) break; p[i] = (x >> (16*i)) & 0xffff; i = i + 1; } return p; }` -/
def to_limbs_fn : function :=
  { fn_return := tptr, fn_callconv := cc_default,
    fn_params := [(id 10, tulong)], fn_vars := [],
    fn_temps := [(id 12, tptr), (id 13, tulong)],
    fn_body := seqs [
      .Scall (some (id 12)) (.Evar (id malloc_id) (.Tfunction [tulong] tptr cc_default)) [ul 32],
      .Sset (id 13) (ul 0),
      .Sloop (seqs [
          .Sifthenelse (cmp .Oeq (t 13) (ul 4)) .Sbreak .Sskip,
          .Sassign (at_ (tp 12) (t 13))
            (bin .Oand (bin .Oshr (t 10) (bin .Omul (ul 16) (t 13))) (ul 65535)),
          .Sset (id 13) (bin .Oadd (t 13) (ul 1))])
        .Sskip,
      .Sreturn (some (tp 12))] }

/-- `u64 of_limbs(u64* p) { r = 0; i = 0; while (1) { if (i == 4) break; r = r | (p[i] << (16*i)); i = i + 1; } return r; }` -/
def of_limbs_fn : function :=
  { fn_return := tulong, fn_callconv := cc_default,
    fn_params := [(id 10, tptr)], fn_vars := [],
    fn_temps := [(id 12, tulong), (id 13, tulong)],
    fn_body := seqs [
      .Sset (id 12) (ul 0),
      .Sset (id 13) (ul 0),
      .Sloop (seqs [
          .Sifthenelse (cmp .Oeq (t 13) (ul 4)) .Sbreak .Sskip,
          .Sset (id 12) (bin .Oor (t 12) (bin .Oshl (at_ (tp 10) (t 13)) (bin .Omul (ul 16) (t 13)))),
          .Sset (id 13) (bin .Oadd (t 13) (ul 1))])
        .Sskip,
      .Sreturn (some (t 12))] }

/-- `int main(void) { r = mul_mod(3, 1431655764); s = inv_mod(3); if (r == 1) { if (s == 1431655764) return 0; } return 1; }` -/
def main_fn : function :=
  { fn_return := tint, fn_callconv := cc_default, fn_params := [], fn_vars := [],
    fn_temps := [(id 12, tulong), (id 13, tulong), (id 14, tptr), (id 15, tulong)],
    fn_body := seqs [
      call 12 mul_mod_id 2 [ul 3, ul 1431655764],
      call 13 inv_mod_id 1 [ul 3],
      .Scall (some (id 14)) (.Evar (id to_limbs_id) (.Tfunction [tulong] tptr cc_default)) [ul 0x123456789abcdef0],
      .Scall (some (id 15)) (.Evar (id of_limbs_id) (.Tfunction [tptr] tulong cc_default)) [tp 14],
      .Sifthenelse (cmp .Oeq (t 12) (ul 1))
        (.Sifthenelse (cmp .Oeq (t 13) (ul 1431655764))
          (.Sifthenelse (cmp .Oeq (t 15) (ul 0x123456789abcdef0)) (.Sreturn (some (il 0))) .Sskip)
          .Sskip)
        .Sskip,
      .Sreturn (some (il 1))] }

/-- The program: no composite type -/
def prog : program :=
  { prog_defs := helpers ++ [malloc_decl,
      (id to_limbs_id, .Gfun (.Internal to_limbs_fn)),
      (id of_limbs_id, .Gfun (.Internal of_limbs_fn)),
      (id P_id, .Gfun (.Internal P_fn)),
      (id mul_mod_id, .Gfun (.Internal mul_mod_fn)),
      (id pow_mod_id, .Gfun (.Internal pow_mod_fn)),
      (id inv_mod_id, .Gfun (.Internal inv_mod_fn)),
      (id main_id, .Gfun (.Internal main_fn))],
    prog_public := [id main_id],
    prog_main := id main_id,
    prog_types := [],
    prog_comp_env := Lib.Maps.PTree.empty composite,
    prog_comp_env_eq := rfl }

/-! ## The checks, the pipeline, the JSON -/

-- Cshmgen succeeds on it, and its Cminor is well typed
#guard Cfrontend.ClightOk.programOk prog
#guard Cfrontend.ClightTy.programTy prog

open CompCert4Lean.Prototype in
/-- The pipeline from Clight (semantics2) to Asm, with the prototype's oracles at `-O0` -/
def toAsm (p : program) : Common.Errors.res X86.Asm.program :=
  Driver.Compiler.transf_clight2_program false cfg (selectionFor cfg) inlineCfg
    (Allocator.regalloc cfg Allocator.AllocationContext.empty) enumeration p

/-- The number of definitions of the Asm program, or the error -/
def asmSummary : String :=
  match toAsm prog with
  | .OK tp => s!"OK: {tp.prog_defs.length} definitions"
  | .Error msg => s!"Error: {PrintC.errText msg}"

#eval asmSummary
-- the pipeline succeeds: the 7 functions and `malloc` (the unused helpers are dropped)
#guard (match toAsm prog with | .OK tp => tp.prog_defs.length | .Error _ => 0) == 8

open CompCert4Lean.Prototype in
/-- The Asm as the JSON the OCaml bridge prints (`compile_c.py`'s interchange) -/
def asmJson : String :=
  match toAsm prog with
  | .OK tp =>
    match enc_AProgram 1000 tp with
    | .ok j => j.compress
    | .error e => s!"codec error: {e}"
  | .Error _ => "no program"

#eval asmJson.length

/-! ## The C text, for `clang` -/

def names : PrintC.Names :=
  { global := fun i => match posToNat i with
      | 1 => some "P" | 2 => some "mul_mod" | 3 => some "pow_mod" | 4 => some "inv_mod" | 5 => some "main"
      | 6 => some "to_limbs" | 7 => some "of_limbs" | 8 => some "malloc"
      | _ => none }

#eval IO.println (PrintC.progText names prog)

/-- The names of the symbols for the bridge (`print_named`: every definition, declaration and
referenced symbol needs one): the runtime helpers and `malloc` by their own names, the rest by
the table. The idents are the decimal strings of the codecs. -/
def bridgeNames : List (String × String) :=
  prog.prog_defs.filterMap fun (i, d) =>
    let n : Option String := match d with
      | .Gfun (.External (.EF_runtime n _) _ _ _) => some (PrintC.rocqStr n)
      | .Gfun (.External .EF_malloc _ _ _) => some "malloc"
      | _ => names.global i
    n.map fun n => (PrintC.pos i, n)

def namesJson : String :=
  "[" ++ ", ".intercalate (bridgeNames.map fun (i, n) => s!"[\"{i}\", \"{n}\"]") ++ "]"

/-- Write the C text, the Asm JSON and the names next to the pilot (`out/`; `bridge/run.sh`
prints, links and runs the Asm in the container) -/
def writeOut (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/spike.c" (PrintC.progText names prog)
  IO.FS.writeFile s!"{dir}/spike.asm.json" (asmJson ++ "\n")
  IO.FS.writeFile s!"{dir}/spike.names.json" (namesJson ++ "\n")

#eval writeOut "/Users/alix/Documents/work/synthesis/aeneas/build/clight-pilot/out"

#print axioms Driver.Compiler.transf_clight2_program_correct

end ClightPilot.Spike
