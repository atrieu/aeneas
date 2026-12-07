module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.LPrint
public import Aeneas.Deep.L.Semantics
public import Aeneas.Deep.L.Ser
public meta import Aeneas.Deep.Tests
public meta import Aeneas.Deep.LPrint
public meta import Aeneas.Deep.L.Semantics
public meta import Aeneas.Deep.L.Ser
@[expose] public section

/-! # The L printer, run inside Lean

The hand-written terms of `Aeneas/Deep/Tests.lean` in the scalar fragment are printed as an
L program (`Aeneas/Deep/LPrint.lean`), parsed back with the vendored text format
(`Aeneas/Deep/L/Ser.lean`) and run with the vendored semantics of L (`L.run`,
`Aeneas/Deep/L/Semantics.lean`); the values are those of the `reducesOn`/`execOn` checks of
`Tests.lean`. -/

namespace Aeneas.Deep.Tests.L

open Aeneas.Deep.Tests Compile LPrint

/-- The L function of a deep term, or a comment -/
def printFn {Γ : List (Ty TypeName)} {τ : Ty TypeName} (name : String)
    (e : Expr TypeName FunName GlobalName ⟨[], []⟩ Γ τ) : String :=
  match compile e with
  | .error u => s!"# {name}: not compiled ({reprStr u})"
  | .ok s =>
    match (functionText name s).run {} with
    | .ok (t, _) => t
    | .error m => s!"# {name}: not printed ({m})"

def progText : String := "\n".intercalate [
  printFn "mul2_add1" mul2_add1.deep,
  printFn "use_mul2_add1" use_mul2_add1.deep,
  printFn "i32_id" i32_id.deep,
  printFn "sum_loop_body" sum_loop.body.deep,
  printFn "sum_loop" sum_loop.deep,
  printFn "sum" sum.deep,
  printFn "pair_sum" pair_sum.deep,
  printFn "pair_fst" pair_fst.deep,
  printFn "mk_pair" mk_pair.deep,
  printFn "lift_add" lift_add.deep,
  printFn "opt_or" opt_or.deep]

-- every function of the fragment is printed (no comment line)
#guard !(progText.splitOn "\n").any (·.startsWith "#")

def prog : _root_.L.Prog :=
  match _root_.L.E2E.parseProgFile progText with
  | .ok pf => pf.fns.toList
  | .error _ => []

#guard prog.length == 11

/-- The text of a program (the `fn` lines of con-agua's format, from the vendored
serialisation) -/
def serProg (p : _root_.L.Prog) : String :=
  "\n".intercalate (p.map fun (n, fd) =>
    let (body, _) := (_root_.L.E2E.serS fd.body).run #[]
    s!"fn {n} {fd.nparams} {fd.nlocals} {body}")

-- the round trip of the text form on the parsed program: what `#deep_l` writes is what
-- con-agua's `e2e-l` reads
-- (`FunDecl` has no decidable equality: the parsed program is compared through its text)
#guard (_root_.L.E2E.parseProgFile (serProg prog)).toOption.map (serProg ·.fns.toList) ==
  some (serProg prog)

/-- Run a function of the program (the memory is empty: no arrays) -/
def runL (f : String) (args : List _root_.L.Word) : Option (List _root_.L.Word) :=
  (_root_.L.run prog 100000 f args {}).toOption.map (·.1)

#guard runL "mul2_add1" [3] == some [7]
-- `2 · 2³¹ + 1` wraps to `1` on `u32` (the model overflows: outside the contract)
#guard runL "mul2_add1" [2147483648] == some [1]
#guard runL "use_mul2_add1" [3, 4] == some [11]
#guard runL "i32_id" [2] == some [2]
#guard runL "sum" [4] == some [12]
#guard runL "sum" [0] == some [0]
-- a pair is two words
#guard runL "pair_sum" [1, 2] == some [3]
#guard runL "pair_fst" [1, 2] == some [1]
#guard runL "mk_pair" [1, 2] == some [1, 2]
#guard runL "lift_add" [6, 3] == some [2]
-- an option is a tag and a word
#guard runL "opt_or" [0, 0, 5] == some [5]
#guard runL "opt_or" [1, 1, 5] == some [1]

end Aeneas.Deep.Tests.L
