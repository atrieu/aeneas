module
public import Lean
public import Aeneas.Deep.CDriver
public import Aeneas.Deep.CompileLCheck
public meta import Aeneas.Deep.CDriver
public meta import Aeneas.Deep.LPrint
public meta import Aeneas.Deep.CompileLCheck
public section

/-! # The driver of the crate theorem (phase L.6)

`#deep_l_theorem crate` states and proves the crate theorem of the closed definitions of a
crate (its functions and globals without type parameters) compiled to L, from the check of
`CompileLCheck` (`crate_correct_checked`). Options: `target := "t"`, for a crate translated for
several targets (the dispatchers are their terms at `t`, `#deep_targets`, whose denotation
theorems take the hypothesis `target = t`); `instances := [(f, targs, cargs, term), …]`, the
instances of generic functions the closed definitions call, each given as a closed deep term
`term` of the function `f` at the type and const arguments `targs`, `cargs`, with its
denotation theorem `term_eq` (the name of a term `foo.deep_x` gives `foo.deep_x_eq`).

The definitions are the closed terms compiled to L by `compileCrate` and not recursive, with a
denotation theorem (`foo.deep_eq` for `foo.deep`, `foo.deep_replace_eq`, `foo.deep_inline_eq`,
`f.deep_target_eq.«t»`), and the instances given, in an order where the callees of each
precede it (the instances first). The check is evaluated once by the driver: the definitions
which do not pass it are left out (with those which call them), and those whose comparisons are
not all equalities on words bring the proof of their instances (`SDef.ownStd`). It defines, in
the namespace of the crate:

- `lSigs`, `lTys`: computable copies of the signatures of the functions and the types of the
  globals of the crate (its tables may be noncomputable), read off its tables by reduction,
  and `l_sigs_eq`, `l_tys_eq`: they are the tables' (a case per constructor, by the kernel);
- `lSummTable`, `lSumm`: the summaries `compileCrate` infers;
- `lDef.«name»`: each definition (`SDef`), `lDefs` the list; `lDefsC`, the list at the copies
  of the tables, and `lProg` their program (`sdefsProg`), which computes: `l_prog_eq`, it is the
  program of the definitions at the tables (`sdefsProg_congr`);
- `lHyps`: the hypotheses of the denotation theorems (`target = t`, the assumptions of models),
  when there are some;
- `lDef.«name»_ok`: what each definition brings (`SDef.OK`: its model, from its denotation
  theorem; the proof of its comparisons when it brings it);
- `l_check`: the check of the definitions, evaluated by the compiled code on the copies of the
  tables (`native_decide`, `checkAll_congr`);
- `l_ok`: what all the definitions bring;
- `l_correct`: the definitions are correct in `lProg` (`crate_correct_checked`).

With `output := "file"`, the program of the theorem is written as con-agua's text
(`LPrint.serProg`, the format `#deep_l` writes). The driver compares it with the program
`compileCrate` produces (the one `#deep_l` prints): at every name of the theorem's program the
two functions are the same text, and the functions of the printed program which are not in the
theorem are counted (the log). -/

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

/-- The reasons of the check, encoded for the driver: one line per definition -/
def whyText (l : List String) : String := "\n".intercalate l

/-- What the driver reads off the outcome of the compiler: the summaries and the functions
compiled and recursive (encoded), and the program -/
abbrev OutcomeData := String × String × L.Prog

def outcomeData {N : Type} (o : CompileL.Outcome N) : OutcomeData :=
  (summsText o.summaries, outcomeText o, o.prog)

/-- The program of the theorem against the printed one (`compileCrate`): the names at which
their functions differ (or which the printed program lacks), and the names of the printed
program which are not in the theorem's -/
meta def progDiff (thm printed : L.Prog) : List String × List String :=
  (thm.filterMap fun (n, fd) => match printed.lookup n with
    | some fd' => if LPrint.serProg [(n, fd)] == LPrint.serProg [(n, fd')] then none else some n
    | none => some n,
   (printed.filter fun (n, _) => (thm.lookup n).isNone).map (·.1))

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

/-- The denotation theorem of a deep term: `foo.deep_eq` for `foo.deep`, `foo.deep_x_eq` for a
variant `foo.deep_x` (`deep_replace`, `deep_inline`, an instance), `f.deep_target_eq.«t»` for
`f.deep_target.«t»` -/
meta def termThm (term : Name) : Name :=
  match term with
  | .str (.str p "deep_target") t => p ++ `deep_target_eq ++ Name.mkSimple t
  | .str p s => if s.startsWith "deep" then .str p (s ++ "_eq") else term.getPrefix ++ `deep_eq
  | _ => term

/-- A definition of the crate theorem, as the driver builds it -/
meta structure LDef where
  /-- the deep term -/
  term : Name
  /-- its denotation theorem -/
  thm : Name
  /-- its name in the reports and in the names of the constants -/
  cname : String
  /-- the constructor of its function or global -/
  fnc : Name
  /-- a closed definition of the crate (not an instance given) -/
  closed : Bool
  /-- a function (not a global) -/
  isFn : Bool
  /-- its key and its name, as syntax -/
  key : Term
  name : Term
  /-- the arguments of its key, as syntax (for the evaluation) -/
  targs : Term
  cargs : Term
  /-- it brings the proof of its comparisons -/
  ownStd : Bool := false
  deriving Inhabited

/-- The leading hypotheses (binders whose types are propositions) of a theorem -/
meta def leadingHyps (thm : Name) : MetaM (Array Lean.Expr) := do
  let ci ← getConstInfo thm
  forallTelescope ci.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then out := out.push ty else break
    -- hypotheses depending on earlier binders are not supported
    return out.filter fun t => !t.hasLooseBVars && !t.hasFVar

/-- The number of the parameters of a deep term (the length of its context) -/
meta def termArity (n : Name) : TermElabM Nat := do
  let args ← deepTypeArgs n
  let mut e := args[7]!
  let mut k := 0
  repeat
    let e' ← whnfD e
    match_expr e' with
    | List.cons _ _ t => e := t; k := k + 1
    | _ => break
  return k

/-- Add a compiled definition, abbreviated -/
meta def addDef (name : Name) (type value : Lean.Expr) : CoreM Unit :=
  addAndCompile (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- Add a theorem checked by the kernel only (no elaboration of its proof) -/
meta def addKernelThm (name : Name) (type value : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })

syntax (name := deepLTheorem) "#deep_l_theorem" ident (&" target" " := " str)?
  (&" instances" " := " "[" term,* "]")? (&" output" " := " str)? : command

/-- State and prove the crate theorem of the closed definitions of a crate -/
elab_rules : command
  | `(#deep_l_theorem $crate:ident $[target := $tgt:str]? $[instances := [$insts,*]]?
      $[output := $outp:str]?) => do
    let cr := crate.getId
    let target := tgt.map (·.getString)
    let terms ← liftTermElabM (crateDeepTerms (some cr) target)
    if terms.isEmpty then throwError "no deep term in the crate {cr}"
    -- the crate parameters, the constructors of its functions and globals
    let (N, F, G, fctors, gctors) ← liftTermElabM do
      let args ← deepTypeArgs terms[0]!.1
      pure (args[0]!, args[1]!, args[2]!, ← enumCtors args[1]!, ← enumCtors args[2]!)
    let some Nn := N.constName? | throwError "unexpected crate parameter {N}"
    let some Fn := F.constName? | throwError "unexpected crate parameter {F}"
    let some Gn := G.constName? | throwError "unexpected crate parameter {G}"
    let (Ni, Fi, Gi) := (mkIdent Nn, mkIdent Fn, mkIdent Gn)
    let id (s : Name) := mkIdent (`_root_ ++ cr ++ s)
    let full (s : Name) := cr ++ s
    -- `DecidableEq` of the functions and the globals (the keys of the definitions compare them)
    for (T, Ti) in [(F, Fi), (G, Gi)] do
      let hasDec ← liftTermElabM do
        try let _ ← synthInstance (← mkAppM ``DecidableEq #[T]); pure true catch _ => pure false
      unless hasDec do elabCommand (← `(deriving instance DecidableEq for $Ti:ident))
    -- the outcome of the compiler: the summaries it infers, the functions it compiles, the
    -- recursive ones
    let (summs, compiled, recursive, printed) ← liftTermElabM do
      let pk ← packageDeepTerms terms
      let out ← mkAppOptM ``Aeneas.Deep.CompileL.compileCrate
        #[pk.N, pk.F, pk.G, pk.instN, pk.dF, pk.dG, pk.reprN, pk.reprF, pk.reprG, pk.decEqN, pk.fns]
      let (t, o, printed) ← unsafe evalExpr OutcomeData (Lean.mkConst ``Aeneas.Deep.OutcomeData)
        (← mkAppM ``Aeneas.Deep.outcomeData #[out]) (safety := .unsafe)
      let (cs, rs) := match o.splitOn "\n" with
        | [a, b] => ((a.splitOn ",").filter (· ≠ ""), (b.splitOn ",").filter (· ≠ ""))
        | _ => ([], [])
      pure (parseSumms t, cs, rs, printed)
    let env ← getEnv
    -- the instances given
    let mut instDefs : Array LDef := #[]
    for s in (insts.map (·.getElems)).getD #[] do
      let `(($f:ident, $ts:term, $cs:term, $e:ident)) := s
        | throwErrorAt s "expected (function, type arguments, const arguments, term)"
      let te ← liftTermElabM (realizeGlobalConstNoOverload e)
      let fc ← liftTermElabM (realizeGlobalConstNoOverload f)
      let key ← `(Aeneas.Deep.CompileLCorrect.DefKey.fn $(mkIdent fc) $ts $cs)
      let name ← `(Aeneas.Deep.CompileLCorrect.instName (N := $Ni) [] [] (CPrint.ctorName $(mkIdent fc)) $ts $cs)
      instDefs := instDefs.push
        { term := te, thm := termThm te, cname := te.toString.replace "." "_", fnc := fc, closed := false,
          isFn := true, key := key, name := name, targs := ts, cargs := cs }
    -- the closed definitions compiled, not recursive, with a denotation theorem
    let mut defs : Array LDef := #[]
    let mut left : Array (String × String) := #[]
    for (n, cname) in terms do
      let ci ← getConstInfo n
      if ci.type.isForall then continue
      let some c := (fctors ++ gctors).find? (ctorCName · == cname) | continue
      if !compiled.contains cname then continue
      if recursive.contains cname then
        left := left.push (cname, "recursive")
        continue
      let thm := termThm n
      unless env.contains thm do
        left := left.push (cname, s!"no denotation theorem {thm}")
        continue
      let isFn := fctors.contains c
      let key ← if isFn then `(Aeneas.Deep.CompileLCorrect.DefKey.fn $(mkIdent c) [] [])
        else `(Aeneas.Deep.CompileLCorrect.DefKey.global $(mkIdent c) [] [])
      let name ← `(Aeneas.Deep.CompileLCorrect.instName (N := $Ni) [] [] (CPrint.ctorName $(mkIdent c)) [] [])
      let nil ← `([])
      defs := defs.push
        { term := n, thm := thm, cname := cname, fnc := c, closed := true, isFn := isFn, key := key,
          name := name, targs := nil, cargs := nil }
    -- callees first (a depth-first post-order), from the constructors each term uses
    let callees (n : Name) : CommandElabM (Array Name) := do
      let some v := (← getConstInfo n).value? | return #[]
      return (v.getUsedConstants.filter fun k => (fctors ++ gctors).contains k)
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
        | some _ => continue
        | none =>
          state := state.insert k false
          let cs ← callees defs[k]!.term
          let ks := cs.toList.filterMap fun c => (List.range defs.size).find? fun j => defs[j]!.fnc == c
          stack := ks.map (·, false) ++ (k, true) :: stack
    let mut all : Array LDef := instDefs ++ order.map (defs[·]!)
    -- the copies of the tables: the signatures and the types read off by reduction
    liftTermElabM do
      let instN ← synthInstance (← mkAppM ``TypeNames #[N])
      let instF ← synthInstance (← mkAppOptM ``FunNames #[F, N, instN])
      let instG ← synthInstance (← mkAppOptM ``GlobalNames #[G, N, instN])
      let sigTy := mkApp (Lean.mkConst ``Sig) N
      let tyTy := mkApp (Lean.mkConst ``Ty) N
      let some sigs ← enumTable F sigTy fun c => do
          instantiateMVars (← whnfD (← mkAppOptM ``FunNames.sig #[F, N, instN, instF, c]))
        | throwError "the functions of {cr} are not an enumeration"
      let some tys ← enumTable G tyTy fun c => do
          instantiateMVars (← whnfD (← mkAppOptM ``GlobalNames.ty #[G, N, instN, instG, c]))
        | throwError "the globals of {cr} are not an enumeration"
      addDef (full `lSigs) (← mkArrow F sigTy) sigs
      addDef (full `lTys) (← mkArrow G tyTy) tys
      -- they are the tables': a case per constructor, by the kernel
      let eqOf (T : Lean.Expr) (Tn : Name) (ctors : Array Name) (copy : Lean.Expr) (orig : Lean.Expr → MetaM Lean.Expr)
          (mk stand real : Lean.Expr) : MetaM Lean.Expr := do
        let motive ← withLocalDeclD `x T fun x => do mkLambdaFVars #[x] (← mkEq (mkApp copy x) (← orig x))
        let minors ← ctors.mapM fun c => mkEqRefl (mkApp copy (Lean.mkConst c))
        let pf ← withLocalDeclD `x T fun x => do
          mkLambdaFVars #[x] (mkAppN (Lean.mkConst (Tn ++ `casesOn) [Level.zero]) (#[motive, x] ++ minors))
        let hfun ← mkAppM ``funext #[pf]
        let _ := (stand, real)
        mkCongrArg mk hfun
      let fsStand := mkApp4 (Lean.mkConst ``CPrint.sigFunSigs) F N instN (Lean.mkConst (full `lSigs))
      let gsStand := mkApp4 (Lean.mkConst ``CPrint.sigGlobalSigs) G N instN (Lean.mkConst (full `lTys))
      let fsReal ← mkAppOptM ``FunNames.toFunSigs #[F, N, instN, instF]
      let gsReal ← mkAppOptM ``GlobalNames.toGlobalSigs #[G, N, instN, instG]
      let pfF ← eqOf F Fn fctors (Lean.mkConst (full `lSigs))
        (fun x => mkAppOptM ``FunNames.sig #[F, N, instN, instF, x]) (mkApp3 (Lean.mkConst ``FunSigs.mk) F N instN)
        fsStand fsReal
      let pfG ← eqOf G Gn gctors (Lean.mkConst (full `lTys))
        (fun x => mkAppOptM ``GlobalNames.ty #[G, N, instN, instG, x]) (mkApp3 (Lean.mkConst ``GlobalSigs.mk) G N instN)
        gsStand gsReal
      addKernelThm (full `l_sigs_eq) (← mkEq fsStand fsReal) pfF
      addKernelThm (full `l_tys_eq) (← mkEq gsStand gsReal) pfG
      -- the summaries
      let summTy := Lean.mkConst ``CompileL.Summ
      let entries ← summs.toArray.mapM fun (n, c, o) => do
        let cs ← mkListLit (Lean.mkConst ``Nat) (c.map mkNatLit)
        let os ← mkListLit (← mkAppM ``Prod #[Lean.mkConst ``Nat, Lean.mkConst ``Nat])
          (← o.mapM fun (a, b) => mkAppM ``Prod.mk #[mkNatLit a, mkNatLit b])
        mkAppM ``Prod.mk #[mkStrLit n, mkApp2 (Lean.mkConst ``CompileL.Summ.mk) cs os]
      let table ← mkListLit (← mkAppM ``Prod #[Lean.mkConst ``String, summTy]) entries.toList
      addDef (full `lSummTable) (← inferType table) table
    elabCommand (← `(
      def $(id `lSumm) : Aeneas.Deep.CompileL.Summs := fun n => (($(id `lSummTable)).lookup n).getD {}))
    -- the check, evaluated on the copies of the tables: the definitions which do not pass it
    -- are left out, and those whose comparisons are not all equalities bring their proof
    -- a definition as a term: at the copies of the tables (its term cast, for the evaluation)
    -- or at the crate's instances (the instances of its term)
    let sdefOf (d : LDef) (stand : Bool) : TermElabM Lean.Expr := do
      let instN ← synthInstance (← mkAppM ``TypeNames #[N])
      let W₀ ← mkAppOptM ``CompileLCorrect.WEnv.closed #[N, instN]
      let tyListTy := mkApp (Lean.mkConst ``List [Level.zero]) (mkApp (Lean.mkConst ``Ty) N)
      let cargListTy := mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``CArg)
      let args ← deepTypeArgs d.term
      let (Γ, τ) := (args[7]!, args[8]!)
      let (fs, gs) := if stand then
          (mkApp4 (Lean.mkConst ``CPrint.sigFunSigs) F N instN (Lean.mkConst (full `lSigs)),
           mkApp4 (Lean.mkConst ``CPrint.sigGlobalSigs) G N instN (Lean.mkConst (full `lTys)))
        else (args[4]!, args[5]!)
      let ts ← Term.elabTermEnsuringType d.targs tyListTy
      let cs ← Term.elabTermEnsuringType d.cargs cargListTy
      Term.synthesizeSyntheticMVarsNoPostponing
      let ts ← instantiateMVars ts
      let cs ← instantiateMVars cs
      let key ← if d.isFn then mkAppOptM ``CompileLCorrect.DefKey.fn #[F, G, N, Lean.mkConst d.fnc, ts, cs]
        else mkAppOptM ``CompileLCorrect.DefKey.global #[F, G, N, Lean.mkConst d.fnc, ts, cs]
      let base ← mkAppM ``CPrint.ctorName #[Lean.mkConst d.fnc]
      let nilT ← mkListLit (mkApp (Lean.mkConst ``Ty) N) []
      let nilC ← mkListLit (Lean.mkConst ``CArg) []
      let name ← mkAppM ``CompileLCorrect.instName #[nilT, nilC, base, ts, cs]
      let e ← if stand then do
          let env' ← mkAppM ``CompileLCorrect.WEnv.env #[← mkAppM ``CompileLCorrect.WEnv.instW #[W₀, nilT, nilC]]
          let ety := mkAppN (Lean.mkConst ``Aeneas.Deep.Expr) #[N, F, G, instN, fs, gs, env', Γ, τ]
          mkAppOptM ``unsafeCast #[none, ety, Lean.mkConst d.term]
        else pure (Lean.mkConst d.term)
      pure <| mkAppN (Lean.mkConst ``CompileLCorrect.SDef.mk)
        #[N, F, G, instN, fs, gs, W₀, key, name, nilT, nilC, Γ, τ, e, toExpr d.ownStd]
    -- the check, evaluated on the copies of the tables: the definitions which do not pass it
    -- are left out, and those whose comparisons are not all equalities bring their proof
    let whyOf (ds : Array LDef) : CommandElabM (Array String) := liftTermElabM do
      let instN ← synthInstance (← mkAppM ``TypeNames #[N])
      let fsStand := mkApp4 (Lean.mkConst ``CPrint.sigFunSigs) F N instN (Lean.mkConst (full `lSigs))
      let gsStand := mkApp4 (Lean.mkConst ``CPrint.sigGlobalSigs) G N instN (Lean.mkConst (full `lTys))
      let W₀ ← mkAppOptM ``CompileLCorrect.WEnv.closed #[N, instN]
      let elems ← ds.mapM (sdefOf · true)
      let sdefTy := mkAppN (Lean.mkConst ``CompileLCorrect.SDef) #[N, F, G, instN, fsStand, gsStand, W₀]
      let list ← mkListLit sdefTy elems.toList
      let why ← mkAppOptM ``CompileLCorrect.checkWhy
        #[N, F, G, instN, fsStand, gsStand, none, none, none, none, none, none, W₀, list, Lean.mkConst (full `lSumm)]
      let t ← unsafe evalExpr' String ``String (← mkAppM ``Aeneas.Deep.whyText #[why]) (safety := .unsafe)
      pure (t.splitOn "\n").toArray
    repeat
      let whys ← whyOf all
      let mut keep : Array LDef := #[]
      let mut dropped := false
      for (d, w) in all.zip whys do
        if w == "" then keep := keep.push d
        else if w == "std" then keep := keep.push { d with ownStd := true }
        else
          left := left.push (d.cname, w)
          dropped := true
      all := keep
      unless dropped do break
    if all.isEmpty then throwError "#deep_l_theorem: no definition passes the check{left}"
    -- the definitions, as terms (their names: the C names, `x` before a leading underscore)
    let nameOf (d : LDef) := Name.mkSimple (if d.cname.startsWith "_" then "x" ++ d.cname else d.cname)
    liftTermElabM do
      for d in all do
        let v ← sdefOf d false
        addDef (cr ++ `lDef ++ nameOf d) (← inferType v) v
      let consts := all.map fun d => Lean.mkConst (cr ++ `lDef ++ nameOf d)
      let ty ← inferType consts[0]!
      let list ← mkListLit ty consts.toList
      addDef (full `lDefs) (← inferType list) list
    -- the definitions at the copies of the tables, and their program, which computes
    elabCommand (← `(
      def $(id `lDefsC) : List (@Aeneas.Deep.CompileLCorrect.SDef $Ni $Fi $Gi _
          (CPrint.sigFunSigs $Fi $Ni $(id `lSigs)) (CPrint.sigGlobalSigs $Gi $Ni $(id `lTys))
          Aeneas.Deep.CompileLCorrect.WEnv.closed) :=
        $(id `l_tys_eq).symm ▸ $(id `l_sigs_eq).symm ▸ $(id `lDefs)))
    elabCommand (← `(
      def $(id `lProg) : L.Prog :=
        @Aeneas.Deep.CompileLCorrect.sdefsProg $Ni $Fi $Gi _ (CPrint.sigFunSigs $Fi $Ni $(id `lSigs))
          (CPrint.sigGlobalSigs $Gi $Ni $(id `lTys)) _ _ _ _ Aeneas.Deep.CompileLCorrect.WEnv.closed
          $(id `lSumm) $(id `lDefsC)))
    elabCommand (← `(
      theorem $(id `l_prog_eq) :
          Aeneas.Deep.CompileLCorrect.sdefsProg Aeneas.Deep.CompileLCorrect.WEnv.closed $(id `lSumm) $(id `lDefs) =
            $(id `lProg) :=
        Aeneas.Deep.CompileLCorrect.sdefsProg_congr Aeneas.Deep.CompileLCorrect.WEnv.closed
          $(id `l_sigs_eq).symm $(id `l_tys_eq).symm $(id `lDefs) $(id `lSumm)))
    -- the hypotheses of the denotation theorems
    let (hyps, hypsOf) ← liftTermElabM do
      let mut hyps : Array Lean.Expr := #[]
      let mut hypsOf : Array (Array Nat) := #[]
      for d in all do
        let hs ← leadingHyps d.thm
        let mut ks := #[]
        for h in hs do
          let mut found := none
          for k in [0:hyps.size] do
            if found.isNone && (← isDefEq hyps[k]! h) then found := some k
          match found with
          | some k => ks := ks.push k
          | none =>
            ks := ks.push hyps.size
            hyps := hyps.push h
        hypsOf := hypsOf.push ks
      if !hyps.isEmpty then
        let conj := hyps.pop.foldr (fun a b => mkAnd a b) hyps.back!
        addDef (full `lHyps) (mkSort Level.zero) conj
      pure (hyps, hypsOf)
    let m := hyps.size
    -- the hypothesis `k` from `h : lHyps`
    let hypProj (k : Nat) : CommandElabM Term := do
      let mut t : Term ← `(h)
      for _ in [0:k] do t ← `(($t).2)
      if k + 1 < m then t ← `(($t).1)
      pure t
    -- what each definition brings
    for d in all, ks in hypsOf do
      let hs ← ks.mapM hypProj
      let n ← liftTermElabM (if d.isFn then termArity d.term else pure 0)
      let xs := (List.range n).toArray.map fun i => mkIdent (Name.mkSimple s!"x{i}")
      let pat ← xs.foldrM (fun x acc => `($x ::ₑ $acc)) (← `(Aeneas.Deep.Env.nil))
      let thm := mkIdent d.thm
      let model ← if d.isFn then
          `(tactic| (intro h₁ h₂ xs; match xs with | $pat:term => exact $thm $hs* $xs*))
        else
          `(tactic| (intro hg; first | exact $thm $hs* | (simp only [Aeneas.Deep.IR.IExpr.denote]; exact $thm $hs*)))
      let std ← if d.ownStd then
          `(tactic| (intro _ s hs
                     have hir := Except.ok.inj ((Eq.symm hs).trans rfl)
                     subst hir
                     simp [Aeneas.Deep.IR.Stmt.std, Aeneas.Deep.IR.SBranches.std, Aeneas.Deep.IR.ICond.std,
                       Aeneas.Deep.IR.IExpr.std, Aeneas.Deep.IR.IExprs.std, Aeneas.Deep.CompileLCorrect.CmpTy,
                       Aeneas.Deep.CompileLCorrect.StdLT, Aeneas.Deep.CompileLCorrect.StdLE,
                       Aeneas.Deep.CompileLCorrect.StdBEq]))
        else `(tactic| exact fun hown => absurd hown (by decide))
      let c := mkIdent (`_root_ ++ cr ++ `lDef ++ nameOf d)
      let thmName := mkIdent (`_root_ ++ cr ++ `lDef ++ (nameOf d).appendAfter "_ok")
      if m == 0 then
        elabCommand (← `(
          theorem $thmName : Aeneas.Deep.CompileLCorrect.SDef.OK Aeneas.Deep.CompileLCorrect.WEnv.closed $c := by
            apply And.intro
            · $model:tactic
            · $std:tactic))
      else
        elabCommand (← `(
          theorem $thmName (h : $(id `lHyps)) :
              Aeneas.Deep.CompileLCorrect.SDef.OK Aeneas.Deep.CompileLCorrect.WEnv.closed $c := by
            apply And.intro
            · $model:tactic
            · $std:tactic))
    -- the check, evaluated
    elabCommand (← `(
      theorem $(id `l_check) :
          Aeneas.Deep.CompileLCorrect.checkAll Aeneas.Deep.CompileLCorrect.WEnv.closed $(id `lDefs) $(id `lSumm) = true :=
        (Aeneas.Deep.CompileLCorrect.checkAll_congr Aeneas.Deep.CompileLCorrect.WEnv.closed
          $(id `l_sigs_eq).symm $(id `l_tys_eq).symm $(id `lDefs) $(id `lSumm)).trans (by native_decide)))
    -- what all bring
    liftTermElabM do
      let defsC := Lean.mkConst (full `lDefs)
      let elemTy ← inferType (Lean.mkConst (cr ++ `lDef ++ nameOf all[0]!))
      let W₀ ← mkAppOptM ``CompileLCorrect.WEnv.closed #[N, ← synthInstance (← mkAppM ``TypeNames #[N])]
      let p ← withLocalDeclD `d elemTy fun d => do mkLambdaFVars #[d] (← mkAppM ``CompileLCorrect.SDef.OK #[W₀, d])
      let lvl ← getLevel elemTy
      let u := match lvl with | .succ u => u | _ => Level.zero
      let body (h? : Option Lean.Expr) : MetaM Lean.Expr := do
        let mut acc := mkApp2 (Lean.mkConst ``CompileLCorrect.forall_mem_nil' [u]) elemTy p
        let mut tail ← mkListLit elemTy []
        for d in all.reverse do
          let c := Lean.mkConst (cr ++ `lDef ++ nameOf d)
          let thm := Lean.mkConst (cr ++ `lDef ++ (nameOf d).appendAfter "_ok")
          let pf := match h? with | some h => mkApp thm h | none => thm
          acc := mkAppN (Lean.mkConst ``CompileLCorrect.forall_mem_cons' [u]) #[elemTy, p, c, tail, pf, acc]
          tail ← mkAppM ``List.cons #[c, tail]
        pure acc
      let stmt ← withLocalDeclD `d elemTy fun d => do
        mkForallFVars #[d] (← mkArrow (← mkAppM ``Membership.mem #[defsC, d]) (mkApp p d).headBeta)
      if m == 0 then
        addKernelThm (full `l_ok) stmt (← body none)
      else
        let hty := Lean.mkConst (full `lHyps)
        let (ty, val) ← withLocalDeclD `h hty fun h => do
          pure (← mkForallFVars #[h] stmt, ← mkLambdaFVars #[h] (← body (some h)))
        addKernelThm (full `l_ok) ty val
    -- the theorem
    let concl ← `(∀ i (hi : i < ($(id `lDefs)).length),
        Aeneas.Deep.CompileLCorrect.CalleeOKV Aeneas.Deep.CompileLCorrect.WEnv.closed ($(id `lDefs))[i].R
          ($(id `lDefs))[i].C $(id `lProg) ($(id `lDefs))[i].name ($(id `lSumm) ($(id `lDefs))[i].name)
          (fun xs => (($(id `lDefs))[i].e).denote xs))
    if m == 0 then
      elabCommand (← `(
        theorem $(id `l_correct) (hplat : System.Platform.numBits = 64) : $concl := by
          rw [← $(id `l_prog_eq)]
          exact Aeneas.Deep.CompileLCorrect.crate_correct_checked Aeneas.Deep.CompileLCorrect.WEnv.closed
            Aeneas.Deep.CompileLCorrect.closed_mono hplat $(id `lSumm) $(id `lDefs) $(id `l_check) $(id `l_ok)))
    else
      elabCommand (← `(
        theorem $(id `l_correct) (hplat : System.Platform.numBits = 64) (h : $(id `lHyps)) : $concl := by
          rw [← $(id `l_prog_eq)]
          exact Aeneas.Deep.CompileLCorrect.crate_correct_checked Aeneas.Deep.CompileLCorrect.WEnv.closed
            Aeneas.Deep.CompileLCorrect.closed_mono hplat $(id `lSumm) $(id `lDefs) $(id `l_check) ($(id `l_ok) h)))
    -- the program, evaluated: written as con-agua's text when asked, and compared with the
    -- program `compileCrate` produces (the one `#deep_l` prints)
    let thmProg ← liftTermElabM do
      unsafe evalExpr L.Prog (Lean.mkConst ``L.Prog) (Lean.mkConst (full `lProg)) (safety := .unsafe)
    let (diff, extra) := progDiff thmProg printed
    let rt := LPrint.roundTrip thmProg
    if let some f := outp then IO.FS.writeFile f.getString (LPrint.serProg thmProg ++ "\n")
    let progMsg := s!"\nthe program: {thmProg.length} functions" ++
      (if rt then "" else ", whose text does not parse back") ++
      (if diff.isEmpty then
        s!", each the function of the printed program at its name ({extra.length} of the printed program are not in the theorem)"
      else s!", differing from the printed program at {diff.length} names: {", ".intercalate diff}") ++
      (match outp with | some f => s!", written to {f.getString}" | none => "")
    let leftMsg := if left.isEmpty then "" else
      s!"\nleft out: {", ".intercalate (left.toList.map fun (n, w) => s!"{n} ({w})")}"
    let ownMsg := if all.all (!·.ownStd) then "" else
      s!"\nwith the proof of their comparisons: {", ".intercalate ((all.filter (·.ownStd)).toList.map (·.cname))}"
    logInfo m!"#deep_l_theorem: {all.size} definitions, callees first: {", ".intercalate (all.toList.map (·.cname))}{progMsg}{ownMsg}{leftMsg}"

end Aeneas.Deep
