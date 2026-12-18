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
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N]

/-- The graph of the program, for the measure of its closure (`Closure.lean`): every instance
reached from the closed functions, through the functions which are not compiled too (their
references are read off the deep terms). An instance which is not in the program is compiled
here as the worklist of `compileCrate` compiles it, for its causes: every blocker of a body
which does not compile to the IR, the message of the compiler to L otherwise. -/
partial def closureNodes (fns : List (AnyDeep N F G)) (o : CompileL.Outcome N) :
    Array Closure.Node := Id.run do
  let inProg : Std.HashMap String Unit := o.prog.foldl (fun m (n, _) => m.insert n ()) {}
  let closed := fns.filter fun f => f.nTypes == 0 && f.nConsts == 0
  let mut work : List (CPrint.Instance N) := closed.map fun f => ⟨f.name, [], []⟩
  let mut seen : Std.HashMap String Unit := {}
  let mut nodes : Array Closure.Node := #[]
  repeat
    match work with
    | [] => break
    | inst :: rest =>
      work := rest
      let name := CPrint.funName inst.base inst.targs inst.cargs
      if seen.contains name then continue
      seen := seen.insert name ()
      let some f := fns.find? (·.name == inst.base) | continue
      if inst.targs.length != f.nTypes || inst.cargs.length != f.nConsts then
        nodes := nodes.push { name, refusal := "not compiled",
                              causes := ["wrong number of arguments"],
                              emitted := inProg.contains name }
        continue
      let callees := CPrint.refInstances f.e inst.targs inst.cargs
      let (refusal, causes) : String × List String :=
        if inProg.contains name then ("", []) else
        match Compile.compile f.e with
        | .error _ => ("not compiled", ((Compile.blockers f.e).map (·.cause)).eraseDups)
        | .ok s =>
          match CompileL.compileFn (fun _ => {}) name (subst inst.targs inst.cargs)
              (substCArg inst.cargs) s with
          | .error m => ("not compiled to L", [m])
          | .ok _ => ("", [])
      nodes := nodes.push { name, refusal, causes, emitted := inProg.contains name,
                            callees := callees.map fun i => CPrint.funName i.base i.targs i.cargs }
      work := work ++ callees
  pure nodes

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
    failures := failures.toArray, notes := notes.toArray, nodes := closureNodes fns o }

end

end Aeneas.Deep.LPrint
