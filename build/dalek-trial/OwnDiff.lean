import Aeneas.Deep.CDriver
import Curve25519Dalek.Deep

namespace OwnDiff
open Lean Meta Elab Command Aeneas.Deep Aeneas.Deep.CPrint

def run {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
    [DecidableEq N] (fns : List (AnyDeep N F G)) : String := Id.run do
  let o := CompileL.compileCrate fns
  let is := CompileLOwn.instances fns o.insts
  let a := CompileLOwn.analyzeAll { strict := true, branches := true } is
  let b := CompileLOwn.analyzeAll {} is
  let kinds := ["setter", "arrayUpdate", "sliceUpdate", "vecPush"]
  let mut out : List String := []
  for (n, sb, _) in b do
    let sa := ((a.find? (·.1 == n)).map (·.2.1)).getD #[]
    let ipA := sa.toList.filter fun s => kinds.contains s.kind && s.decision == .inPlace
    let ipB := sb.toList.filter fun s => kinds.contains s.kind && s.decision == .inPlace
    if ipA.length != ipB.length then
      let reasons := sa.toList.filterMap fun s => if kinds.contains s.kind then
          match s.decision with | .copy w => some s!"{s.kind}:{w}" | .inPlace => some s!"{s.kind}:IP" else none
      out := out ++ [s!"{n}: strict {ipA.length}, general {ipB.length}; strict sites: {" ".intercalate reasons}"]
  pure ("\n".intercalate out)

syntax (name := ownDiffCmd) "#own_diff" str ident : command

elab_rules : command
  | `(#own_diff $path:str $crate:ident) => do
    let terms ← liftTermElabM (crateDeepTerms (some crate.getId))
    let txt ← liftTermElabM do
      let pk ← packageDeepTerms terms
      let app := mkAppN (Lean.mkConst ``OwnDiff.run)
        #[pk.N, pk.F, pk.G, pk.instN, pk.dF, pk.dG, pk.reprN, pk.reprF, pk.reprG, pk.decEqN, pk.fns]
      unsafe evalExpr' String ``String app (safety := .unsafe)
    IO.FS.writeFile path.getString txt
    logInfo m!"written"

end OwnDiff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#own_diff "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/owndiff.txt" Curve25519Dalek
