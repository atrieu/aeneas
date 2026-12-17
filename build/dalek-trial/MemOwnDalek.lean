import Aeneas.Deep.CDriver
import Aeneas.Deep.MemCorrect
import Curve25519Dalek.SubtleModels

/-! The ownership discipline of the memory semantics (`Mem.ownFn`, proved sufficient by
`Mem.execM_of_execU`; the C printer runs it since phase M.4) against the former discipline of
the printer (`Own.check`, phase M.0), on the generic bodies of a crate: how many bodies each
accepts, the bodies the former accepts which the proved one refuses, and the bodies the check
of the lifetime of the locals (`Mem.lifeFn`) refuses. The bodies are checked at the instances
none of whose type parameters holds a view (`Mem.TVars.flat`). -/

namespace MemOwn
open Lean Meta Elab Command Aeneas.Deep Aeneas.Deep.CPrint Aeneas.Deep.Compile

def run {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
    [DecidableEq N] (fns : List (AnyDeep N F G)) : String :=
  -- the generic bodies, at the instances none of whose type parameters holds a view (the
  -- summaries are those of the instances, phase M.5c)
  letI : Mem.TVars N := Mem.TVars.flat
  Id.run do
  let lookup (table : List (String × List Bool)) (f : F) (i : Nat) : Bool :=
    match table.lookup (ctorName f) with
    | some flags => flags.getD i true
    | none => true
  let t0 := ownOracle fns
  -- the summaries of the proved discipline: the fixpoint the printer computes
  let (tM, stable) := memOracle fns
  let mut compiled := 0
  let mut ok0 := 0
  let mut okM := 0
  let mut both := 0
  let mut only0 : List String := []
  let mut onlyM : List String := []
  -- the accepted bodies, and the functions of the crate each compiled body calls
  let mut acc0 : List String := []
  let mut accM : List String := []
  let mut callsOf : List (String × List String) := []
  -- among the bodies the proved discipline accepts: a view of a local outlives it
  let mut dead : List String := []
  for f in fns do
    match compile f.e with
    | .error _ => pure ()
    | .ok s =>
      compiled := compiled + 1
      let a := match Own.check (lookup t0) id s with | .ok _ => true | .error _ => false
      let b := Mem.ownFn (summaryOf tM) s
      let bok := match b with | .ok _ => true | .error _ => false
      if a then ok0 := ok0 + 1
      if bok then okM := okM + 1
      if a then acc0 := acc0 ++ [f.name]
      if bok then accM := accM ++ [f.name]
      if bok && !Mem.lifeFn (summaryOf tM) s then dead := dead ++ [f.name]
      callsOf := callsOf ++ [(f.name, (s.calls.filterMap fun c =>
        match c.f with
        | .crate fn => some (ctorName fn)
        | .prim _ => none).eraseDups)]
      if a && bok then both := both + 1
      if a && !bok then
        only0 := only0 ++ [s!"{f.name}: {match b with | .error e => reprStr e | .ok _ => ""}"]
      if !a && bok then onlyM := onlyM ++ [f.name]
  -- the accepted bodies all of whose callees with a deep term are accepted, transitively (a
  -- callee without a deep term is external to the crate)
  let known := fns.map (·.name)
  let closed (acc : List String) : Nat := Id.run do
    let mut set := acc
    for _ in [0:128] do
      let next := set.filter fun n =>
        ((callsOf.lookup n).getD []).all fun c => set.contains c || !known.contains c
      if next.length == set.length then break
      set := next
    pure set.length
  let cl0 := closed acc0
  let clM := closed accM
  -- the functions with a deep term which the accepted bodies call and which are not accepted
  let blocking : List String := (accM.flatMap fun n =>
    ((callsOf.lookup n).getD []).filter fun c => known.contains c && !accM.contains c).eraseDups
  pure (s!"bodies compiled to the IR: {compiled}\naccepted by Own.check (M.0): {ok0}\n" ++
    s!"accepted with every function of the crate they call, transitively: M.0 {cl0}, proved {clM}\n" ++
    s!"accepted by Mem.ownFn (proved): {okM}\naccepted by both: {both}\n" ++
    s!"the summaries of the proved discipline are a fixpoint: {stable}\n" ++
    s!"accepted by Mem.ownFn, refused by Mem.lifeFn (the lifetime of the locals): {dead.length}\n" ++
    "\n".intercalate dead ++ (if dead.isEmpty then "" else "\n") ++
    s!"--- accepted by M.0 only ({only0.length}):\n" ++ "\n".intercalate only0 ++
    s!"\n--- accepted by the proved discipline only ({onlyM.length}):\n" ++ "\n".intercalate onlyM ++
    s!"\n--- called by an accepted body, with a deep term, not accepted ({blocking.length}):\n" ++
    "\n".intercalate blocking ++ "\n")

syntax (name := memOwnCmd) "#mem_own" str ident : command

elab_rules : command
  | `(#mem_own $path:str $crate:ident) => do
    let terms ← liftTermElabM (crateDeepTerms (some crate.getId))
    let txt ← liftTermElabM do
      let pk ← packageDeepTerms terms
      let app := mkAppN (Lean.mkConst ``MemOwn.run)
        #[pk.N, pk.F, pk.G, pk.instN, pk.dF, pk.dG, pk.reprN, pk.reprF, pk.reprG, pk.decEqN, pk.fns]
      unsafe evalExpr' String ``String app (safety := .unsafe)
    IO.FS.writeFile path.getString txt
    logInfo m!"{txt.take 400}"

end MemOwn

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#mem_own "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/memown.txt" Curve25519Dalek
