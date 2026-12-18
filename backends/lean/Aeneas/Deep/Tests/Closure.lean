module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.Compile
public import Aeneas.Deep.Blockers
public import Aeneas.Deep.Closure
public meta import Aeneas.Deep.Tests
public meta import Aeneas.Deep.Compile
public meta import Aeneas.Deep.Blockers
public meta import Aeneas.Deep.Closure
@[expose] public section

/-! # The measure of the coverage: tests

The blockers of a term (`Compile.blockers`), its references (`Compile.refs`) and the closure
of an output (`Closure.analyse`): stage 0 of "Dalek coverage: the plan" (`PLAN-compiler.md`). -/

namespace Aeneas.Deep.Tests

open Aeneas.Std Result

local notation "U32T" => Ty.scalar (ScalarTy.u UScalarTy.U32)
local notation "DeepExpr" => Expr TypeName FunName GlobalName

/-! ## Every blocker of a term

`Compile.blockers` lists every node the compiler does not compile, where `compile` reports the
first (`#deep_report check` compares the two on every term of the environment). -/

/-- Two calls outside the closed world, and the pair which an `index_mut` primitive returns
passed as a value (its backward function escapes): the compiler reports the first leaf -/
def two_leaves.deep : DeepExpr ⟨[], []⟩ [.array U32T (.lit 4 (by decide)), .scalar (.u .Usize)]
    (.result U32T) :=
  .bind (.app (.leaf (.fn "f") (.arrow (.scalar (.u .Usize)) (.result U32T)) (fun _ => .ok 0#u32))
          (.var (.succ .zero))) .var
    (.bind (.call (.prim .arrayIndexMut) [U32T] [.lit 4 (by decide)]
        [.array U32T (.lit 4 (by decide)), .scalar (.u .Usize)]
        (.result (.tuple [U32T, .arrow U32T (.array U32T (.lit 4 (by decide)))])) rfl rfl
        (.cons (.var (.succ .zero)) (.cons (.var (.succ (.succ .zero))) .nil))) .var
      (.app (.leaf (.fn "g")
          (.arrow (.tuple [U32T, .arrow U32T (.array U32T (.lit 4 (by decide)))]) (.result U32T))
          (fun p => .ok p.1)) (.var .zero)))

#guard (Compile.blockers mul2_add1.deep).isEmpty
#guard (Compile.blockers sum_loop.deep).isEmpty
#guard (Compile.blockers arr_incr.deep).isEmpty
#guard (Compile.blockers (choose.deep (T := Unit))).map (·.cause) == ["lambda", "lambda"]
#guard (Compile.blockers arr_borrow.deep).map (·.cause) == ["closureVar"]
#guard (match Compile.compile two_leaves.deep with
  | .error u => u.cause
  | .ok _ => "") == "leaf fn f"
#guard (Compile.blockers two_leaves.deep).map (·.cause) == ["leaf fn f", "leaf fn g", "closureVar"]

/-- The references of a term to the closed world, in a body which does not compile too -/
example : (Compile.refs use_incr.deep).length = 3 := by decide
#guard (Compile.refs two_leaves.deep).isEmpty

/-! ## The closure of an output

`Closure.analyse` measures the graph of an output (the instances, why one is not in the
output, the instances each refers to): `main` calls `f` and `g`; `g` does not compile and
calls `k`, which only it reaches and which calls a function without a body. -/

def graph : Array Closure.Node := #[
  { name := "main", callees := ["f", "g"] },
  { name := "f", callees := ["h"] },
  { name := "g", refusal := "not compiled", causes := ["leaf fn x", "closureVar"], callees := ["k"] },
  { name := "h" },
  { name := "k", emitted := false, callees := ["ext"] },
  { name := "alone" }]

-- `f`, `h` and `alone` are closed; `main` is kept open by `g`, `k` by the missing `ext`
#guard (Closure.analyse {} graph).headline ==
  "closure: 3 of 7 instances closed (42%); 5 compiled (1 of them reached through refused functions only: not in the file), 2 missing"
#guard (Closure.analyse { roots := ["f"] } graph).headline ==
  "closure: 2 of 2 instances closed (100%); 2 compiled, 0 missing"
#guard (Closure.analyse { skip := ["g"] } graph).headline ==
  "closure: 4 of 6 instances closed (66%); 5 compiled (1 of them reached through refused functions only: not in the file), 1 missing"
-- By groups: `main` needs the three (the leaf, the residue which takes `closureVar`, the body
-- of `ext`); nothing closes before the last
#guard ((Closure.analyse
    { roots := ["main", "alone"],
      groups := [("1", ["leaf fn x"]), ("2", []), ("3", ["no body"])] } graph).text.splitOn "\n") ==
  ["closure: 3 of 7 instances closed (42%); 5 compiled (1 of them reached through refused functions only: not in the file), 2 missing",
   "roots (2): the instances the root reaches, those which are missing, and what keeps it open",
   "  open       6    2  main  <- 1, 2, 3",
   "  closed     1    0  alone",
   "groups: the missing instances of the group, the instances of the output it keeps open, those it alone keeps open, and the instances closed once the groups up to it are done",
   "                                     3 (42%)  today",
   "       1          1          0       3 (42%)  1",
   "       1          1          0       3 (42%)  2",
   "       1          2          1       7 (100%)  3",
   "the cut: the missing instances by the instances of the output which depend on them",
   "       2  ext  [no body: ext]",
   "       1  g  [leaf fn x; closureVar]"]
-- The file of a graph reads back
#guard (Closure.parse (Closure.serialize graph)).map (·.line) == graph.map (·.line)

end Aeneas.Deep.Tests
