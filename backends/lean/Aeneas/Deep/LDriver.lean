module
public import Lean
public import Aeneas.Deep.CDriver
public import Aeneas.Deep.CompileLAuto
public meta import Aeneas.Deep.CDriver
public meta import Aeneas.Deep.CompileLAuto
public section

/-! # The driver of the crate theorem (phase L.6)

`#deep_l_theorem crate` states and proves the crate theorem of the closed definitions of a
crate (its functions and globals without type parameters), in an order where the callees of
each precede it (from the constructors of the crate's enumerations of functions and globals
each deep term uses; a recursive definition is refused). It defines, in the namespace of the
crate:

- `lDefs`, the definitions (`DefInst`), each named as its call sites name it, its term the deep
  term `foo.deep`; `lSumm`, the summaries `compileCrate` infers for them, and `lProg`, their
  program (`defsProg`), the program `#deep_l` prints;
- `l_correct_of`: the definitions are correct (`CalleeOKV`) in any program holding their
  compiled functions at their names (`crate_correct_rec`, by `l_defs_ok` and
  `l_crate_callees`: the denotation theorems `foo.deep_eq` relate the models);
- `l_compiled`, `l_names`: each definition compiles to L, the names of `lProg` are distinct,
  evaluated by the compiled code (`native_decide`); `l_pure`, when a definition consumes a
  parameter (the summaries are then a table by name): the globals and the functions which are
  not in `Result` consume none, evaluated too;
- `l_correct`: the definitions are correct in `lProg`. -/

namespace Aeneas.Deep

/-- The summaries of a crate, encoded for the driver: a line per instance, its name, its
consumed parameters and its owned positions -/
def summsText (l : List (String × CompileL.Summ)) : String :=
  String.join <| l.map fun (n, s) =>
    n ++ "\t" ++ ",".intercalate (s.consumed.map toString) ++ "\t" ++
      ",".intercalate (s.owned.map fun (a, b) => s!"{a}:{b}") ++ "\n"

/-- The functions compiled and the recursive ones of an outcome, encoded for the driver -/
def outcomeText {N : Type} (o : CompileL.Outcome N) : String :=
  ",".intercalate (o.prog.map (·.1)) ++ "\n" ++ ",".intercalate o.recursive

open Lean Meta Elab Command CPrint

/-- The summaries back from their encoding -/
meta def parseSumms (t : String) : List (String × List Nat × List (Nat × Nat)) :=
  (t.splitOn "\n").filterMap fun line =>
    match line.splitOn "\t" with
    | [n, c, o] =>
      let nums (s : String) := (s.splitOn ",").filterMap String.toNat?
      let pairs := (o.splitOn ",").filterMap fun p => match p.splitOn ":" with
        | [a, b] => do pure (← a.toNat?, ← b.toNat?)
        | _ => none
      some (n, nums c, pairs)
    | _ => none

/-- The C name of a constructor of an enumeration, as `ctorName` computes it from its `Repr`
(the last component of its name, a quote written `_q`) -/
meta def ctorCName (c : Name) : String :=
  String.join (c.getString!.toList.map fun ch => if ch == '\'' then "_q" else ch.toString)

/-- The constructors of an enumeration (an inductive type with no parameter and no field) -/
meta def enumCtors (T : Lean.Expr) : MetaM (Array Name) := do
  let .const Tn _ := T | return #[]
  let some (.inductInfo iv) := (← getEnv).find? Tn | return #[]
  return iv.ctors.toArray

syntax (name := deepLTheorem) "#deep_l_theorem" ident : command

/-- State and prove the crate theorem of the closed definitions of a crate -/
elab_rules : command
  | `(#deep_l_theorem $crate:ident) => do
    let cr := crate.getId
    let terms ← liftTermElabM (crateDeepTerms (some cr))
    if terms.isEmpty then throwError "no deep term in the crate {cr}"
    -- the crate parameters, the constructors of its functions and globals
    let (N, F, G, fctors, gctors) ← liftTermElabM do
      let args ← deepTypeArgs terms[0]!.1
      pure (args[0]!, args[1]!, args[2]!, ← enumCtors args[1]!, ← enumCtors args[2]!)
    let some Nn := N.constName? | throwError "unexpected crate parameter {N}"
    let some Fn := F.constName? | throwError "unexpected crate parameter {F}"
    let some Gn := G.constName? | throwError "unexpected crate parameter {G}"
    -- the outcome of the compiler: the summaries it infers, the functions it compiles, the
    -- recursive ones
    let (summs, compiled, recursive) ← liftTermElabM do
      let pk ← packageDeepTerms terms
      let out ← mkAppOptM ``Aeneas.Deep.CompileL.compileCrate
        #[pk.N, pk.F, pk.G, pk.instN, pk.dF, pk.dG, pk.reprN, pk.reprF, pk.reprG, pk.decEqN, pk.fns]
      let t ← unsafe evalExpr' String ``String
        (← mkAppM ``Aeneas.Deep.summsText #[← mkAppOptM ``Aeneas.Deep.CompileL.Outcome.summaries #[pk.N, out]])
        (safety := .unsafe)
      let o ← unsafe evalExpr' String ``String (← mkAppM ``Aeneas.Deep.outcomeText #[out]) (safety := .unsafe)
      let (cs, rs) := match o.splitOn "\n" with
        | [a, b] => ((a.splitOn ",").filter (· ≠ ""), (b.splitOn ",").filter (· ≠ ""))
        | _ => ([], [])
      pure (parseSumms t, cs, rs)
    -- the closed definitions compiled and not recursive: a deep term with no parameter, its
    -- constructor
    let mut defs : Array (Name × Name × String) := #[]
    let mut left : Array String := #[]
    for (n, cname) in terms do
      let ci ← getConstInfo n
      if ci.type.isForall then continue
      let some c := (fctors ++ gctors).find? (ctorCName · == cname) | continue
      if !compiled.contains cname || recursive.contains cname then
        left := left.push cname
        continue
      defs := defs.push (n, c, cname)
    -- the callees of each: the constructors its term uses
    let callees (n : Name) : CommandElabM (Array Name) := do
      let some v := (← getConstInfo n).value? | return #[]
      return (v.getUsedConstants.filter fun k => (fctors ++ gctors).contains k)
    -- the definitions calling one left out are left out
    let mut changed := true
    while changed do
      changed := false
      let mut keep := #[]
      for d in defs do
        let cs ← callees d.1
        if cs.any fun c => !(defs.any (·.2.1 == c)) then
          left := left.push d.2.2
          changed := true
        else keep := keep.push d
      defs := keep
    -- callees first (a depth-first post-order), refusing a cycle
    let mut order : Array Nat := #[]
    let mut state : Std.HashMap Nat Bool := {}
    for root in [0:defs.size] do
      let mut stack : List (Nat × Bool) := [(root, false)]
      while !stack.isEmpty do
        let (k, post) := stack.head!
        stack := stack.tail
        if post then
          state := state.insert k true
          order := order.push k
          continue
        match state.get? k with
        | some true => continue
        | some false => throwError "#deep_l_theorem: {defs[k]!.2.2} is recursive (state its group by hand)"
        | none =>
          state := state.insert k false
          let cs ← callees defs[k]!.1
          let ks := cs.toList.filterMap fun c => (List.range defs.size).find? fun j => defs[j]!.2.1 == c
          stack := ks.map (·, false) ++ (k, true) :: stack
    let ns := cr
    let id (s : Name) := mkIdent (`_root_ ++ ns ++ s)
    let (Ni, Fi, Gi) := (mkIdent Nn, mkIdent Fn, mkIdent Gn)
    -- `DecidableEq` of the functions (the recursion of the crate theorem overrides them)
    let hasDec ← liftTermElabM do
      try let _ ← synthInstance (← mkAppM ``DecidableEq #[F]); pure true catch _ => pure false
    unless hasDec do elabCommand (← `(deriving instance DecidableEq for $Fi:ident))
    -- the definitions
    let elems ← order.toList.mapM fun k => do
      let (n, c, _) := defs[k]!
      `(⟨Aeneas.Deep.CompileLCorrect.instName (N := $Ni) [] [] (CPrint.ctorName $(mkIdent c)) [] [], [], [], _, _,
          $(mkIdent n)⟩)
    elabCommand (← `(
      def $(id `lDefs) : List (Aeneas.Deep.CompileLCorrect.DefInst (F := $Fi) (G := $Gi)
          (Aeneas.Deep.CompileLCorrect.WEnv.closed (N := $Ni))) := [$(elems.toArray),*]))
    -- the summaries: when no definition consumes a parameter, `consumed := []` literally, so that a
    -- pure callee consumes nothing by `rfl` (the names do not reduce)
    let noneConsumed := summs.all fun (_, c, _) => c.isEmpty
    let sElems ← summs.mapM fun (n, c, o) => do
      let cs := c.map fun k => Syntax.mkNumLit (toString k)
      let os ← o.mapM fun (a, b) => `(($(Syntax.mkNumLit (toString a)), $(Syntax.mkNumLit (toString b))))
      `(($(Syntax.mkStrLit n), ({ consumed := [$(cs.toArray),*], owned := [$(os.toArray),*] } :
          Aeneas.Deep.CompileL.Summ)))
    if noneConsumed then
      elabCommand (← `(
        def $(id `lSumm) : Aeneas.Deep.CompileL.Summs := fun n =>
          { consumed := [], owned :=
              ((([$(sElems.toArray),*] : List (String × Aeneas.Deep.CompileL.Summ)).lookup n).getD {}).owned }))
    else
      elabCommand (← `(
        def $(id `lSumm) : Aeneas.Deep.CompileL.Summs := fun n =>
          (([$(sElems.toArray),*] : List (String × Aeneas.Deep.CompileL.Summ)).lookup n).getD {}))
    elabCommand (← `(
      def $(id `lProg) : L.Prog :=
        Aeneas.Deep.CompileLCorrect.defsProg Aeneas.Deep.CompileLCorrect.WEnv.closed $(id `lSumm) $(id `lDefs)))
    -- when a definition consumes a parameter, the summaries are a table by name: that the pure
    -- definitions (the globals, the functions which are not in `Result`) consume none is
    -- evaluated
    unless noneConsumed do
      elabCommand (← `(
        theorem $(id `l_pure) : ∀ i (hi : i < ($(id `lDefs)).length),
            ($(id `lDefs))[i].τ.isResult = false →
              ($(id `lSumm) ($(id `lDefs))[i].name).consumed = [] := by
          have h : ($(id `lDefs).all fun d =>
              d.τ.isResult || ($(id `lSumm) d.name).consumed.isEmpty) = true := by native_decide
          intro i hi hτ
          have h' := List.all_eq_true.mp h ($(id `lDefs))[i] (List.getElem_mem hi)
          simpa [hτ] using h'))
    let callees ← if noneConsumed then `(tactic| l_crate_callees)
      else `(tactic| l_crate_callees $(id `l_pure))
    -- the theorem, for any program holding the compiled functions
    elabCommand (← `(
      theorem $(id `l_correct_of) (prog : L.Prog) (hplat : System.Platform.numBits = 64)
          (hall : Aeneas.Deep.CompileLCorrect.AllocOK prog) (hdiv : Aeneas.Deep.CompileLCorrect.DivIn prog)
          (hcomp : ∀ d ∈ $(id `lDefs), (d.fd? Aeneas.Deep.CompileLCorrect.WEnv.closed $(id `lSumm)).isSome = true)
          (hlook : ∀ d ∈ $(id `lDefs),
            prog.lookup d.name = d.fd? Aeneas.Deep.CompileLCorrect.WEnv.closed $(id `lSumm)) :
          ∀ i (hi : i < ($(id `lDefs)).length),
            Aeneas.Deep.CompileLCorrect.CalleeOKV Aeneas.Deep.CompileLCorrect.WEnv.closed ($(id `lDefs))[i].R
              ($(id `lDefs))[i].C prog ($(id `lDefs))[i].name ($(id `lSumm) ($(id `lDefs))[i].name)
              ($(id `lDefs))[i].model := by
        refine Aeneas.Deep.CompileLCorrect.crate_correct_rec Aeneas.Deep.CompileLCorrect.WEnv.closed prog
          Aeneas.Deep.CompileLCorrect.closed_mono hall hplat hdiv.divOK $(id `lSumm) $(id `lDefs) ?_ ?_
        · l_defs_ok hlook hcomp
        · $callees:tactic))
    -- the checks, evaluated, and the theorem in the program of the definitions
    elabCommand (← `(
      theorem $(id `l_compiled) :
          ($(id `lDefs).all fun d => (d.fd? Aeneas.Deep.CompileLCorrect.WEnv.closed $(id `lSumm)).isSome) = true := by
        native_decide))
    elabCommand (← `(
      theorem $(id `l_names) : ($(id `lDefs).map Aeneas.Deep.CompileLCorrect.DefInst.name).Nodup ∧
          ∀ d ∈ $(id `lDefs), d.name ≠ "__udiv64" ∧ d.name ≠ "__urem64" ∧ d.name ≠ "__alloc" := by
        native_decide))
    elabCommand (← `(
      theorem $(id `l_correct) (hplat : System.Platform.numBits = 64) :
          ∀ i (hi : i < ($(id `lDefs)).length),
            Aeneas.Deep.CompileLCorrect.CalleeOKV Aeneas.Deep.CompileLCorrect.WEnv.closed ($(id `lDefs))[i].R
              ($(id `lDefs))[i].C $(id `lProg) ($(id `lDefs))[i].name ($(id `lSumm) ($(id `lDefs))[i].name)
              ($(id `lDefs))[i].model := by
        have hcomp : ∀ d ∈ $(id `lDefs),
            (d.fd? Aeneas.Deep.CompileLCorrect.WEnv.closed $(id `lSumm)).isSome = true := by
          simpa using $(id `l_compiled)
        exact $(id `l_correct_of) _ hplat
          (Aeneas.Deep.CompileLCorrect.defsProg_allocOK _ _ _ fun d hd => ($(id `l_names).2 d hd).2.2)
          (Aeneas.Deep.CompileLCorrect.defsProg_divIn _ _ _ fun d hd =>
            ⟨($(id `l_names).2 d hd).1, ($(id `l_names).2 d hd).2.1⟩)
          hcomp (fun d hd => Aeneas.Deep.CompileLCorrect.defsProg_lookup _ _ _ $(id `l_names).1 d hd (hcomp d hd))))
    let leftMsg := if left.isEmpty then "" else
      s!"\nleft out (not compiled, recursive, or calling those): {", ".intercalate left.toList}"
    logInfo m!"#deep_l_theorem: {order.size} definitions, callees first: {", ".intercalate (order.toList.map fun k => defs[k]!.2.2)}{leftMsg}"

end Aeneas.Deep
