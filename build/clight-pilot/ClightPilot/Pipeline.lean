import CompCert4Lean.Driver.ClightCompiler
import CompCert4Lean.Cfrontend.ClightOk
import CompCert4Lean.Cfrontend.ClightTy
import CompCert4Lean.Prototype.Services
import CompCert4Lean.Prototype.Codecs
import CompCert4Lean.Allocator.Allocator
import ClightPilot.PrintC

/-! # The pipeline: from a Clight program to the Asm and its JSON

compcert4lean's pipeline from Clight (semantics2) to x86-64 Asm, `transf_clight2_program` (the
one `transf_clight2_program_correct` is about), with the prototype's oracles at `-O0`, and the
Asm as the JSON the OCaml bridge prints (`bridge/run.sh`). -/

namespace ClightPilot.Pipeline

open CompCert4Lean CompCert4Lean.Prototype
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posToNat)

/-- The pipeline from Clight (semantics2) to Asm, with the prototype's oracles at `-O0` -/
def toAsm (p : Cfrontend.Clight.program) : Common.Errors.res X86.Asm.program :=
  Driver.Compiler.transf_clight2_program false cfg (selectionFor cfg) inlineCfg
    (Allocator.regalloc cfg Allocator.AllocationContext.empty) enumeration p

/-- The checks under which the pipeline is known to succeed and its Cminor to be well typed -/
def checks (p : Cfrontend.Clight.program) : List String :=
  (if Cfrontend.ClightOk.programOk p then [] else ["ClightOk.programOk fails"]) ++
  (if Cfrontend.ClightTy.programTy p then [] else ["ClightTy.programTy fails"])

/-- The Asm program, or the error of the pipeline -/
def asm (p : Cfrontend.Clight.program) : Except String X86.Asm.program :=
  match toAsm p with
  | .OK tp => pure tp
  | .Error msg => throw (PrintC.errText msg)

/-- The Asm as the JSON of the interchange (`enc_AProgram`) -/
def asmJson (tp : X86.Asm.program) : Except String String :=
  match enc_AProgram 1000 tp with
  | .ok j => pure j.compress
  | .error e => throw s!"codec error: {e}"

/-- The names of the symbols for the bridge (`print_named`: every definition, declaration and
referenced symbol needs one), from the table of the globals -/
def namesJson (p : Cfrontend.Clight.program) (names : List (Nat × String)) : Except String String := do
  let mut out := []
  for (i, d) in p.prog_defs do
    let n ← match d with
      | .Gfun (.External (.EF_runtime n _) _ _ _) => pure (PrintC.rocqStr n)
      | .Gfun (.External (.EF_external n _) _ _ _) => pure (PrintC.rocqStr n)
      | .Gfun (.External .EF_malloc _ _ _) => pure "malloc"
      | _ => match names.lookup (posToNat i) with
        | some n => pure n
        | none => throw s!"no name for the global {posToNat i}"
    out := out ++ [s!"[\"{posToNat i}\", \"{n}\"]"]
  pure ("[" ++ ", ".intercalate out ++ "]")

end ClightPilot.Pipeline
