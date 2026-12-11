module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Compile
public import Aeneas.Deep.CPrint
public import Aeneas.Deep.CompileL
public import Aeneas.Deep.CompileLOwn
public import Aeneas.Deep.L.Syntax
public import Aeneas.Deep.L.Ser
@[expose] public section

/-! # The text form of the L programs (`#deep_l`)

`#deep_l "file.l" crate` (`CDriver.lean`) compiles the deep terms of a crate to L with
`Aeneas.Deep.CompileL.compileCrate` and writes the program in the text format of con-agua's
`e2e-l` (`Aeneas/Deep/L/Ser.lean`, vendored: one `fn NAME NPARAMS NLOCALS BODY` per line),
which `e2e-l run` interprets with L's reference semantics and `e2e-l asm` compiles to x86-64
with con-agua's verified compiler. The text is checked per program: it is parsed back and
compared, so that what the file holds is the program the compiler produced (the compiler
is the object of the correctness theorem of phase L, the serialisation is not). -/

namespace Aeneas.Deep.LPrint

open Aeneas.Std Aeneas.Deep.IR
open CPrint (AnyDeep Report)

/-- The text of a program -/
def serProg (p : L.Prog) : String :=
  "\n".intercalate (p.map fun (n, fd) =>
    let (body, _) := (L.E2E.serS fd.body).run #[]
    s!"fn {n} {fd.nparams} {fd.nlocals} {body}")

/-- The text parsed back is the text (the program has no decidable equality: the texts
are compared) -/
def roundTrip (p : L.Prog) : Bool :=
  match L.E2E.parseProgFile (serProg p) with
  | .ok pf => serProg pf.fns.toList == serProg p
  | .error _ => false

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N]

/-- Compile the crate and print it; the report lists the functions not compiled and the
recursive instances (outside the correctness theorem of phase L), the parameters each instance
consumes (its summary, phase L.5d G4), and the stores the
analysis of phase L.5 would do in place (`CompileLOwn`: a summary per configuration in the
notes, the decisions of each instance with consumed parameters, calls and loop states as
comments of the text) -/
def program (fns : List (AnyDeep N F G)) : Report :=
  let o := CompileL.compileCrate fns
  let failures := o.failures.map (s!"# " ++ ·) ++
    o.recursive.map (s!"# {·}: recursive (outside the theorem of phase L)") ++
    (if roundTrip o.prog then [] else ["# the text does not parse back to the program"])
  let consumed := o.summaries.filterMap fun (n, sm) =>
    if sm.consumed.isEmpty then none else some s!"# {n}: consumes its parameters {sm.consumed}"
  let (notes, stores) := CompileLOwn.report fns o.insts
  let stores := stores.map (s!"# stores: " ++ ·)
  let text := serProg o.prog ++ "\n" ++ "\n".intercalate (failures ++ consumed ++ notes.map (s!"# " ++ ·) ++ stores) ++ "\n"
  { text, printed := o.prog.length - 3, total := o.prog.length - 3 + o.failures.length,
    failures := failures.toArray, notes := notes.toArray }

end

end Aeneas.Deep.LPrint
