module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.CompileL
public import Aeneas.Deep.LPrint
public import Aeneas.Deep.L.Semantics
public import Aeneas.Deep.L.Ser
public meta import Aeneas.Deep.Tests
public meta import Aeneas.Deep.CompileL
public meta import Aeneas.Deep.LPrint
public meta import Aeneas.Deep.L.Semantics
public meta import Aeneas.Deep.L.Ser
@[expose] public section

/-! # The L compiler, run inside Lean

The hand-written terms of `Aeneas/Deep/Tests.lean` in the scalar fragment are compiled to L
(`Aeneas/Deep/CompileL.lean`) and run with the vendored semantics of L (`L.run`,
`Aeneas/Deep/L/Semantics.lean`); the values are those of the `reducesOn`/`execOn` checks of
`Tests.lean`. The text form (`LPrint.serProg`) is checked to parse back to the program. -/

namespace Aeneas.Deep.Tests.L

open Aeneas.Deep.Tests Compile CompileL LPrint

/-- The L function of a deep term (a closed one) -/
def compileTo {Γ : List (Ty TypeName)} {τ : Ty TypeName} (name : String)
    (e : Expr TypeName FunName GlobalName ⟨[], []⟩ Γ τ) : Option (String × _root_.L.FunDecl) :=
  match compile e with
  | .error _ => none
  | .ok s =>
    match compileFn id id s with
    | .ok (fd, _) => some (name, fd)
    | .error _ => none

def fns : List (Option (String × _root_.L.FunDecl)) := [
  compileTo "mul2_add1" mul2_add1.deep,
  compileTo "use_mul2_add1" use_mul2_add1.deep,
  compileTo "i32_id" i32_id.deep,
  compileTo "sum_loop_body" sum_loop.body.deep,
  compileTo "sum_loop" sum_loop.deep,
  compileTo "sum" sum.deep,
  compileTo "pair_sum" pair_sum.deep,
  compileTo "pair_fst" pair_fst.deep,
  compileTo "mk_pair" mk_pair.deep,
  compileTo "lift_add" lift_add.deep,
  compileTo "opt_or" opt_or.deep]

-- every function of the fragment compiles
#guard fns.all (·.isSome)

def prog : _root_.L.Prog := fns.filterMap id

-- the text form parses back to the program (what `#deep_l` writes is what con-agua's
-- `e2e-l` reads)
#guard roundTrip prog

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
