import Lean
import Aeneas.Deep.CDriver
import ClightPilot.Gen
import ClightPilot.Pipeline

/-! # The driver of the generator

`#deep_clight "path" crate` generates the Clight of the deep terms of the crate `crate` (as
`#deep_c` prints its C: the instances reachable from the closed functions, `Gen.genProgram`),
adds a `main` running the `checks` (`Gen.Check`: a function, its arguments, the expected value;
`main` returns the number of failures), runs the checks `ClightOk.programOk` and
`ClightTy.programTy` and the pipeline to Asm, and writes `path.c` (the C text, `PrintC`, for
`clang`), `path.asm.json` (the Asm for the bridge) and `path.names.json` (the names of the
globals for the bridge). Options as `#deep_c`: `target := "t"`, `entries := [...]`,
`closure := "file"` (the graph of the output, for `#deep_closure`). -/

namespace ClightPilot

open Lean Meta Elab Command Aeneas.Deep
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posToNat)

syntax (name := deepClight) "#deep_clight" str (ident)? (&" target" " := " str)?
  (&" entries" " := " term:max)? (&" checks" " := " term:max)? (&" closure" " := " str)? : command

/-- The names of the globals for the C text -/
def namesOf (r : Gen.Report) : PrintC.Names :=
  { global := fun i => r.names.lookup (posToNat i) }

elab_rules : command
  | `(#deep_clight $path:str $[$crate:ident]? $[target := $tgt:str]? $[entries := $ent:term]?
      $[checks := $chk:term]? $[closure := $clo:str]?) => do
    let terms ← liftTermElabM (crateDeepTerms (crate.map (·.getId)) (tgt.map (·.getString)))
    if terms.isEmpty then throwError "no deep term in the environment"
    let (report, skipped, nc) ← liftTermElabM do
      let pk ← packageDeepTerms terms
      let strTy := Lean.mkConst ``String
      let tyN := mkApp (Lean.mkConst ``Aeneas.Deep.Ty) pk.N
      let entElt ← mkAppM ``Prod #[strTy, ← mkAppM ``Prod
        #[← mkAppM ``List #[tyN], ← mkAppM ``List #[Lean.mkConst ``Aeneas.Deep.CArg]]]
      let entries ← match ent with
        | some t => do
          let v ← Term.elabTerm t (some (← mkAppM ``List #[entElt]))
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars v
        | none => mkAppOptM ``List.nil #[entElt]
      let app := mkAppN (Lean.mkConst ``Gen.genProgram)
        #[pk.N, pk.F, pk.G, pk.instN, pk.dF, pk.dG, pk.reprN, pk.reprF, pk.reprG, pk.decEqN, pk.fns, entries]
      let r ← unsafe evalExpr' Gen.Report ``ClightPilot.Gen.Report app (safety := .unsafe)
      pure (r, pk.skipped, pk.nc)
    let checks ← match chk with
      | some t => liftTermElabM do
        let ty ← mkAppM ``List #[Lean.mkConst ``ClightPilot.Gen.Check]
        let v ← Term.elabTermEnsuringType t (some ty)
        Term.synthesizeSyntheticMVarsNoPostponing
        unsafe evalExpr (List Gen.Check) ty (← instantiateMVars v)
      | none => pure []
    let p := path.getString
    let prog ← match Gen.withMain report checks with
      | .ok p => pure p
      | .error e => do
        -- the program without the main, for reading
        if let some prog := report.prog then IO.FS.writeFile s!"{p}.c" (PrintC.progText (namesOf report) prog)
        let protos := report.protos.filter fun pr => checks.any (·.fn == pr.name)
        let sig (pr : Gen.Proto) := s!"{pr.name}({", ".intercalate (pr.args.map PrintC.cty)}) : {PrintC.cty pr.ret}"
        throwError "the program does not assemble: {e}\nthe functions of the checks: {", ".intercalate (protos.map sig)}"
    IO.FS.writeFile s!"{p}.c" (PrintC.progText (namesOf report) prog)
    let checkMsgs := Pipeline.checks prog
    let asmMsg ← match Pipeline.asm prog with
      | .ok tp =>
        match Pipeline.asmJson tp with
        | .ok j => do
          IO.FS.writeFile s!"{p}.asm.json" (j ++ "\n")
          pure s!"the pipeline: OK, {tp.prog_defs.length} Asm definitions ({p}.asm.json)"
        | .error e => pure s!"the pipeline: OK, but the codec fails: {e}"
      | .error e => pure s!"the pipeline fails: {e}"
    match Pipeline.namesJson prog report.names with
    | .ok j => IO.FS.writeFile s!"{p}.names.json" (j ++ "\n")
    | .error e => logWarning m!"{e}"
    let closureMsg ← closureOf report.nodes terms nc (clo.map (·.getString))
    let skippedMsg := if skipped.isEmpty then "" else
      s!"\nskipped (parameters the driver cannot instantiate): {", ".intercalate skipped.toList}"
    let ncMsg := if nc.isEmpty then "" else
      s!"\nnoncomputable deep terms (not evaluable): {nc.size}: {", ".intercalate nc.toList}"
    let notesMsg := if report.notes.isEmpty then "" else s!"\n{"\n".intercalate report.notes.toList}"
    let checksMsg := if checkMsgs.isEmpty then "the checks: programOk, programTy" else
      "the checks: " ++ ", ".intercalate checkMsgs
    logInfo m!"deep_clight: {report.generated} / {report.total} function instances generated to {p}.c ({terms.size} deep terms); {checks.length} checks in main{closureMsg}{skippedMsg}{ncMsg}{notesMsg}\n{checksMsg}\n{asmMsg}\n{"\n".intercalate report.failures.toList}"

end ClightPilot
