module
public import Lean
public import Aeneas.Deep.Report
public import Aeneas.Deep.CPrint
public import Aeneas.Deep.LPrint
public import Aeneas.Deep.Closure
public meta import Aeneas.Deep.CPrint
public meta import Aeneas.Deep.LPrint
public meta import Aeneas.Deep.Closure
public section

/-! # The driver of the C printer

`#deep_c "file.c" crate` compiles the deep terms of the crate `crate` (the namespace of its
generated enumerations; all the crates of the environment when omitted) with
`Aeneas.Deep.Compile.compile`, prints the instances reachable from the closed functions
with the trusted printer (`Aeneas.Deep.CPrint.program`) and writes the translation unit
to `file.c`. Options: `externals := [(name, definition), …]` gives the C definitions of
the opaque types (by C name), `entries := [(name, targs, cargs), …]` asks for instances
of generic functions. `target := "t"`, for a crate translated for several targets, prints
the program at the configuration `t`: the dispatchers are their terms at `t` (`#deep_targets`,
`Target.lean`). `closure := "file"` writes the graph of the output (every instance
reached, in the output or not, with the causes of its refusal and the instances it refers to)
to a file, which `#deep_closure "file"` measures (`Closure.lean`): the instances which are
closed (their whole call tree is in the output) from a set of roots, and what keeps the
others open. `#deep_l` has the same option.

The deep terms are packaged as `AnyDeep` values: a generic term is instantiated with `Nat`
for its type parameters and `0` for its const generics (the printer only reads the
descriptors), and the tables of the crate (parameters of the type of the terms, possibly
noncomputable) are replaced by computable stand-ins through `unsafeCast`, which is sound
because the constructors of the terms do not store them: the crate's own instances when
they are computable, otherwise their signatures read off by reduction with no
implementations (the printers never evaluate one). The C name of a definition is
derived from its Lean name as the printer of the deep terms derives the constructors of
`FunName` (so that the definitions and the call sites agree): the crate namespace is
dropped, and every byte which is not an identifier character becomes `_`. -/

namespace Aeneas.Deep

open Lean Meta Elab Command CPrint

/-- A C identifier from a Lean name string, as `name_ctor` in `ExtractDeep.ml`: every byte
which is not an identifier character becomes `_` (and the quote `_q`, as in the printer) -/
meta def cNameOfLean (s : String) : String :=
  String.join <| s.toUTF8.toList.map fun b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '_' then c.toString else if c == '\'' then "_q" else "_"

/-- The arguments `N F G instN instF instG σ Γ τ` of the type of a deep term, under its
binders -/
meta def deepTypeArgs (n : Name) : TermElabM (Array Lean.Expr) := do
  let ci ← getConstInfo n
  forallTelescope ci.type fun _ ty => do
    let ty ← whnfD ty
    pure ty.getAppArgs

/-- The crate of a deep term: the namespace of its enumeration of type names (`N`), which
is the namespace the printer of the deep terms derived the constructor names from -/
meta def crateOf (n : Name) : TermElabM (Option Name) := do
  match (← deepTypeArgs n)[0]? with
  | some (Lean.Expr.const tn _) => pure (some tn.getPrefix)
  | _ => pure none

/-- The deep terms of the environment (of the crate `crate`, if given), with their C
names. At a configuration `target` (a crate translated for several targets), the term of a
dispatcher is its term at the configuration, `f.deep_target.«t»` (`#deep_targets`), under the
name of the dispatcher. -/
meta def crateDeepTerms (crate : Option Name) (target : Option String := none) :
    TermElabM (Array (Name × String)) := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if !n.isInternal && n.getString! == "deep" then acc.push n else acc
  let names := names.qsort (fun a b => a.toString < b.toString)
  let names ← names.filterM isDeepTerm
  let mut out := #[]
  for n in names do
    let some c ← crateOf n | continue
    if let some crate := crate then
      unless c == crate do continue
    let cs := (n.components.map Name.toString).dropLast.drop c.components.length
    out := out.push (variantOf env target n, cNameOfLean (".".intercalate cs))
  pure out

/-- `0 : Usize` (`Usize.ofNat 0` with its bound proved by `decide`) -/
meta def usizeZero : MetaM Lean.Expr := do
  let ofNat := Lean.mkConst ``Aeneas.Std.Usize.ofNat
  let .forallE _ _ body _ ← inferType ofNat | throwError "unexpected type of Usize.ofNat"
  let .forallE _ hty _ _ := body.instantiate1 (mkRawNatLit 0)
    | throwError "unexpected type of Usize.ofNat"
  let h ← mkDecideProof (← whnfR hty.consumeMData)
  pure (mkApp2 ofNat (mkRawNatLit 0) h)

/-- Instantiate the parameters of a deep term: the types with `Nat`, the const generics
with `0`, the instances by synthesis. Returns the term, its type and the numbers of type
and const-generic parameters; `none` for a parameter the driver cannot instantiate. -/
meta def instantiateDeep (n : Name) : TermElabM (Option (Lean.Expr × Lean.Expr × Nat × Nat)) := do
  let ci ← getConstInfo n
  let lvls := ci.levelParams.map fun _ => Level.zero
  let mut e := Lean.mkConst n lvls
  let mut ty := ci.type.instantiateLevelParams ci.levelParams lvls
  let mut nT := 0
  let mut nC := 0
  repeat
    let .forallE _ bt body bi := ty | break
    let mut arg := none
    try
      if bt.isSort then
        nT := nT + 1
        arg := some (Lean.mkConst ``Nat)
      else if bt.isConstOf ``Aeneas.Std.Usize then
        nC := nC + 1
        arg := some (← usizeZero)
      else if bi.isInstImplicit then
        arg := some (← synthInstance bt)
    catch _ => pure ()
    let some a := arg | return none
    e := mkApp e a
    ty := body.instantiate1 a
  pure (some (e, ty, nT, nC))

/-- The deep terms of a crate packaged as a `List AnyDeep` expression, with the crate
parameters and the `Repr` instances the printers need, and the terms skipped (parameters
the driver cannot instantiate) or noncomputable -/
structure Packaged where
  N : Lean.Expr
  F : Lean.Expr
  G : Lean.Expr
  instN : Lean.Expr
  dF : Lean.Expr
  dG : Lean.Expr
  reprN : Lean.Expr
  reprF : Lean.Expr
  reprG : Lean.Expr
  decEqN : Lean.Expr
  fns : Lean.Expr
  skipped : Array String
  nc : Array String

/-- A computable copy of the table `t : T → α` of an enumeration `T` (an inductive type whose
constructors have no fields), as a `casesOn` on the constructors whose entries are the
values of `t` reduced at each constructor (`entry`); `none` if `T` is not an enumeration -/
meta def enumTable (T α : Lean.Expr) (entry : Lean.Expr → MetaM Lean.Expr) : MetaM (Option Lean.Expr) := do
  let .const Tn us := T | return none
  let some (.inductInfo iv) := (← getEnv).find? Tn | return none
  unless iv.numParams == 0 && iv.numIndices == 0 do return none
  let mut minors := #[]
  for c in iv.ctors do
    unless (← getConstInfoCtor c).numFields == 0 do return none
    minors := minors.push (← entry (Lean.mkConst c us))
  let u ← getLevel α
  withLocalDeclD `x T fun x => do
    let motive := Lean.mkLambda `_ .default T α
    mkLambdaFVars #[x] (mkAppN (Lean.mkConst (Tn ++ `casesOn) (u :: us)) (#[motive, x] ++ minors))

/-- The computable stand-ins for the function and global tables of a crate whose instances
are noncomputable: the signatures (types) of the instance `inst`, read off by reduction,
with no implementations (`CPrint.sigFunSigs`/`sigGlobalSigs`); `none` if the names are
not an enumeration or a signature does not reduce to a structure -/
meta def sigFunNamesOf (F N instN inst : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let sigTy := mkApp (Lean.mkConst ``Aeneas.Deep.Sig) N
  let entry (c : Lean.Expr) : MetaM Lean.Expr := do
    let e ← whnfD (← mkAppOptM ``Aeneas.Deep.FunNames.sig #[F, N, instN, inst, c])
    unless e.isAppOfArity ``Aeneas.Deep.Sig.mk 3 do throwError "the signature does not reduce: {e}"
    instantiateMVars e
  try
    let some table ← enumTable F sigTy entry | return none
    return some (← mkAppOptM ``CPrint.sigFunSigs #[F, N, instN, table])
  catch _ => return none

meta def sigGlobalNamesOf (G N instN inst : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let tyTy := mkApp (Lean.mkConst ``Aeneas.Deep.Ty) N
  let entry (c : Lean.Expr) : MetaM Lean.Expr := do
    let e ← whnfD (← mkAppOptM ``Aeneas.Deep.GlobalNames.ty #[G, N, instN, inst, c])
    unless e.getAppFn.isConst && (← isConstructorApp e) do throwError "the type does not reduce: {e}"
    instantiateMVars e
  try
    let some table ← enumTable G tyTy entry | return none
    return some (← mkAppOptM ``CPrint.sigGlobalSigs #[G, N, instN, table])
  catch _ => return none

meta def packageDeepTerms (terms : Array (Name × String)) : TermElabM Packaged := do
  -- the crate parameters, from the first term
  let args ← deepTypeArgs terms[0]!.1
  unless args.size == 9 do throwError "unexpected type of {terms[0]!.1}"
  let (N, F, G, instN) := (args[0]!, args[1]!, args[2]!, args[3]!)
  -- the function and global tables of the crate: the crate's instances when they are
  -- computable (the L compiler reads the signatures of the callees from them); otherwise
  -- (a crate with axiomatized externals) their signatures without the implementations,
  -- read off the instances by reduction; the dummy instances if that fails (the C printer
  -- reads the signatures from the call nodes)
  let realInst (cls : Name) (a b : Lean.Expr) : TermElabM (Option (Lean.Expr × Bool)) := do
    try
      let inst ← synthInstance (← mkAppOptM cls #[a, b, instN])
      let inst ← instantiateMVars inst
      let some c := inst.getAppFn.constName? | return none
      return some (inst, !isNoncomputable (← getEnv) c)
    catch _ => return none
  let dF ← match ← realInst ``Aeneas.Deep.FunNames F N with
    | some (i, true) => mkAppOptM ``Aeneas.Deep.FunNames.toFunSigs #[F, N, instN, i]
    | some (i, false) => do
      match ← sigFunNamesOf F N instN i with
      | some d => pure d
      | none => mkAppOptM ``CPrint.dummyFunSigs #[F, N, instN]
    | none => mkAppOptM ``CPrint.dummyFunSigs #[F, N, instN]
  let dG ← match ← realInst ``Aeneas.Deep.GlobalNames G N with
    | some (i, true) => mkAppOptM ``Aeneas.Deep.GlobalNames.toGlobalSigs #[G, N, instN, i]
    | some (i, false) => do
      match ← sigGlobalNamesOf G N instN i with
      | some d => pure d
      | none => mkAppOptM ``CPrint.dummyGlobalSigs #[G, N, instN]
    | none => mkAppOptM ``CPrint.dummyGlobalSigs #[G, N, instN]
  let anyTy := mkAppN (Lean.mkConst ``CPrint.AnyDeep) #[N, F, G, instN, dF, dG]
  let mut elems := #[]
  let mut skipped := #[]
  let mut nc := #[]
  for (n, cname) in terms do
    -- a deep term without compiled code (a shallow leaf of it refers to a
    -- noncomputable function) cannot be evaluated; it is outside the fragment anyway
    if isNoncomputable (← getEnv) n then
      nc := nc.push cname
      continue
    let some (e, ety, nT, nC) ← instantiateDeep n
      | skipped := skipped.push cname; continue
    let a := (← whnfD ety).getAppArgs
    unless a.size == 9 do throwError "unexpected type of {n}"
    let ty' := mkAppN (Lean.mkConst ``Aeneas.Deep.Expr) #[N, F, G, instN, dF, dG, a[6]!, a[7]!, a[8]!]
    let e' ← mkAppOptM ``unsafeCast #[none, ty', e]
    elems := elems.push <| mkAppN (Lean.mkConst ``CPrint.AnyDeep.mk)
      #[N, F, G, instN, dF, dG, toExpr cname, toExpr nT, toExpr nC, a[6]!, a[7]!, a[8]!, e']
  let fns ← mkListLit anyTy elems.toList
  let reprN ← synthInstance (mkApp (Lean.mkConst ``Repr [Level.zero]) N)
  let reprF ← synthInstance (mkApp (Lean.mkConst ``Repr [Level.zero]) F)
  let reprG ← synthInstance (mkApp (Lean.mkConst ``Repr [Level.zero]) G)
  let decEqN ← synthInstance (← mkAppM ``DecidableEq #[N])
  pure { N, F, G, instN, dF, dG, reprN, reprF, reprG, decEqN, fns, skipped, nc }

/-- The node, in the graph of an output (`Closure.lean`), of a deep term without parameters
which is not evaluable (the drivers leave it out): its blockers and its references, by
reduction. The second component: its references at type arguments, which are not followed. -/
meta def ncNode (n : Name) (cname : String) : TermElabM (Option (Closure.Node × Nat)) := do
  let some (e, _, nT, nC) ← instantiateDeep n | return none
  unless nT == 0 && nC == 0 do return none
  let causes ← blockerReasons e
  let rs ← reduceList (← mkAppM ``Compile.refs #[e])
  let mut callees : Array String := #[]
  let mut generic := 0
  for r in rs do
    let r ← whnfD r
    let args := r.getAppArgs
    unless args.size == 6 do throwError "unexpected reference {← ppExpr r}"
    let some c := (← whnfD args[3]!).constName? | throwError "unexpected reference {← ppExpr r}"
    unless (← whnfD args[4]!).isAppOf ``List.nil && (← whnfD args[5]!).isAppOf ``List.nil do
      generic := generic + 1
      continue
    let name := String.join (c.getString!.toList.map fun ch => if ch == '\'' then "_q" else ch.toString)
    unless callees.contains name do callees := callees.push name
  pure (some ({ name := cname, refusal := "not evaluable",
                causes := if causes.isEmpty then ["not evaluable"] else causes.toList,
                callees := callees.toList, emitted := false }, generic))

/-- The graph of an output with the terms which are not evaluable, written to `file` if
given; the line of its closure for the log -/
meta def closureOf (nodes : Array Closure.Node) (terms : Array (Name × String))
    (nc : Array String) (file : Option String) : CommandElabM String := do
  let mut nodes := nodes
  let mut generic := 0
  for (n, cname) in terms do
    unless nc.contains cname do continue
    -- a term whose blockers or references do not reduce is a node with no cause but that
    let r ← try liftTermElabM (ncNode n cname) catch _ =>
      pure (some ({ name := cname, refusal := "not evaluable", causes := ["not evaluable"],
                    emitted := false }, 0))
    if let some (node, k) := r then
      nodes := nodes.push node
      generic := generic + k
  if let some f := file then IO.FS.writeFile f (Closure.serialize nodes)
  let note := if generic == 0 then "" else
    s!" ({generic} references at type arguments, in terms which are not evaluable, are not followed)"
  pure s!"\n{(Closure.analyse {} nodes).headline}{note}"

syntax (name := deepC) "#deep_c" str (ident)? (&" target" " := " str)? (&" externals" " := " term:max)?
  (&" entries" " := " term:max)? (&" closure" " := " str)? : command

/-- Compile and print the deep terms of a crate to a C file -/
elab_rules : command
  | `(#deep_c $path:str $[$crate:ident]? $[target := $tgt:str]? $[externals := $ext:term]? $[entries := $ent:term]?
      $[closure := $clo:str]?) => do
    let terms ← liftTermElabM (crateDeepTerms (crate.map (·.getId)) (tgt.map (·.getString)))
    if terms.isEmpty then throwError "no deep term in the environment"
    let report ← liftTermElabM do
      let pk ← packageDeepTerms terms
      let (N, F, G, instN, dF, dG, fns) := (pk.N, pk.F, pk.G, pk.instN, pk.dF, pk.dG, pk.fns)
      let (skipped, nc) := (pk.skipped, pk.nc)
      let strTy := Lean.mkConst ``String
      let extElt ← mkAppM ``Prod #[strTy, strTy]
      let externals ← match ext with
        | some t => do
          let v ← Term.elabTerm t (some (← mkAppM ``List #[extElt]))
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars v
        | none => mkAppOptM ``List.nil #[extElt]
      let tyN := mkApp (Lean.mkConst ``Aeneas.Deep.Ty) N
      let entElt ← mkAppM ``Prod #[strTy, ← mkAppM ``Prod
        #[← mkAppM ``List #[tyN], ← mkAppM ``List #[Lean.mkConst ``Aeneas.Deep.CArg]]]
      let entries ← match ent with
        | some t => do
          let v ← Term.elabTerm t (some (← mkAppM ``List #[entElt]))
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars v
        | none => mkAppOptM ``List.nil #[entElt]
      let app := mkAppN (Lean.mkConst ``CPrint.program)
        #[N, F, G, instN, dF, dG, pk.reprN, pk.reprF, pk.reprG, pk.decEqN, fns, externals, entries]
      let r ← unsafe evalExpr' Report ``Aeneas.Deep.CPrint.Report app (safety := .unsafe)
      pure (r, skipped, nc)
    let (report, skipped, nc) := report
    IO.FS.writeFile path.getString report.text
    let closureMsg ← closureOf report.nodes terms nc (clo.map (·.getString))
    let skippedMsg := if skipped.isEmpty then "" else
      s!"\nskipped (parameters the driver cannot instantiate): {", ".intercalate skipped.toList}"
    let ncMsg := if nc.isEmpty then "" else
      s!"\nnoncomputable deep terms (not evaluable): {nc.size}: {", ".intercalate nc.toList}"
    let ownMsg := if report.ownRefused == 0 then "" else
      s!"\nrefused by the ownership discipline: {report.ownRefused}"
    let lifeMsg := if report.lifeRefused == 0 then "" else
      s!"\nrefused by the check of the lifetime of the locals: {report.lifeRefused}"
    let notesMsg := if report.notes.isEmpty then "" else s!"\n{"\n".intercalate report.notes.toList}"
    logInfo m!"deep_c: {report.printed} / {report.total} function instances printed to {path.getString} ({terms.size} deep terms){closureMsg}{skippedMsg}{ncMsg}{ownMsg}{lifeMsg}{notesMsg}\n{"\n".intercalate report.failures.toList}"

syntax (name := deepL) "#deep_l" str (ident)? (&" target" " := " str)? (&" closure" " := " str)? : command

/-- Compile and print the closed deep terms of a crate as an L program file (the con-agua
pilot, `Aeneas.Deep.LPrint`) -/
elab_rules : command
  | `(#deep_l $path:str $[$crate:ident]? $[target := $tgt:str]? $[closure := $clo:str]?) => do
    let terms ← liftTermElabM (crateDeepTerms (crate.map (·.getId)) (tgt.map (·.getString)))
    if terms.isEmpty then throwError "no deep term in the environment"
    let (report, skipped, nc) ← liftTermElabM do
      let pk ← packageDeepTerms terms
      let app := mkAppN (Lean.mkConst ``LPrint.program)
        #[pk.N, pk.F, pk.G, pk.instN, pk.dF, pk.dG, pk.reprN, pk.reprF, pk.reprG, pk.decEqN, pk.fns]
      let r ← unsafe evalExpr' Report ``Aeneas.Deep.CPrint.Report app (safety := .unsafe)
      pure (r, pk.skipped, pk.nc)
    IO.FS.writeFile path.getString report.text
    let closureMsg ← closureOf report.nodes terms nc (clo.map (·.getString))
    let skippedMsg := if skipped.isEmpty then "" else
      s!"\nskipped (parameters the driver cannot instantiate): {", ".intercalate skipped.toList}"
    let ncMsg := if nc.isEmpty then "" else
      s!"\nnoncomputable deep terms (not evaluable): {nc.size}: {", ".intercalate nc.toList}"
    let notesMsg := if report.notes.isEmpty then "" else
      s!"\nstores in place (analysis of phase L.5):\n{"\n".intercalate report.notes.toList}"
    logInfo m!"deep_l: {report.printed} / {report.total} closed functions printed to {path.getString} ({terms.size} deep terms){closureMsg}{skippedMsg}{ncMsg}{notesMsg}\n{"\n".intercalate report.failures.toList}"

syntax (name := deepClosure) "#deep_closure" str (&" roots" " := " term:max)?
  (&" skip" " := " term:max)? (&" groups" " := " term:max)? (&" top" " := " num)? : command

/-- Measure the closure of an output from its graph (the file `#deep_c` and `#deep_l` write
with `closure := "file"`): `roots` are the instances to measure from (all of them when
omitted), `skip` leaves out the instances whose name contains one of the texts, `groups`
gathers the causes (a label and the texts which a cause of the group contains, in order:
the stages of a plan), `top` is the number of lines of the open tables (`Closure.analyse`). -/
elab_rules : command
  | `(#deep_closure $path:str $[roots := $roots:term]? $[skip := $skip:term]?
      $[groups := $groups:term]? $[top := $top:num]?) => do
    let strs := mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``String)
    let evalStrs (t : Option (TSyntax `term)) : CommandElabM (List String) := do
      let some t := t | pure []
      liftTermElabM do
        let v ← Term.elabTermEnsuringType t (some strs)
        Term.synthesizeSyntheticMVarsNoPostponing
        unsafe evalExpr (List String) strs (← instantiateMVars v)
    let roots ← evalStrs roots
    let skip ← evalStrs skip
    let groups ← match groups with
      | none => pure []
      | some t => liftTermElabM do
        let ty ← mkAppM ``List #[← mkAppM ``Prod #[Lean.mkConst ``String, strs]]
        let v ← Term.elabTermEnsuringType t (some ty)
        Term.synthesizeSyntheticMVarsNoPostponing
        unsafe evalExpr (List (String × List String)) ty (← instantiateMVars v)
    let nodes := Closure.parse (← IO.FS.readFile path.getString)
    if nodes.isEmpty then throwError "no instance in {path.getString}"
    let o : Closure.Options := { roots, skip, groups }
    let o := match top with
      | some k => { o with top := k.getNat }
      | none => o
    logInfo m!"{(Closure.analyse o nodes).text}"

end Aeneas.Deep
