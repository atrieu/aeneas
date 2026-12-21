module
public import Aeneas.Deep.Basic
public import Aeneas.Deep.IR
public import Aeneas.Deep.Compile
public import Aeneas.Deep.CPrint
public import Aeneas.Deep.CompileL
public import Std.Data.HashMap
@[expose] public section

/-! # The stores in place: the analysis (phase L.5b)

The compiler to L copies a container at every store into it (`arrayUpdate`, `sliceUpdate`,
`vecPush`, the application of the backward function of a borrow): a fresh block of the
arena, the words of the container, then the element. A store can be done in place, in the
block of the container, when the container is *dead* after it (no later read of the
variable holding it) and *owned* (no other live variable references its block). This
module decides it, site by site, over the IR of the compiled instances; it is untrusted and
only reports (`PLAN-compiler.md`, phase L.5): the compiler does the stores in place within
a function by rules of its own, which it proves (phase L.5c, `CompileLInPlace.lean`), and
the analysis measures what the later steps would add.

The analysis is an alias analysis over the blocks of the arena, by abstract values (`AV`):
every block allocated by the body is a *root*; a value knows the roots it may reference
and, for a container, the root of the block of its elements (`outer`). A store at a
container read through a variable `v` (possibly under projections) is in place when `v`
occurs once in the statement performing it and not in its continuation, when the root of
the block is known, and when no other variable occurring there or later references it.
Some roots are *pinned*: blocks the body does not own (a parameter, the result of a call,
the state of a loop), whose stores are copies. Three configurations of the analysis
(`Mode`) measure the three later steps of the phase: within a function (`L.5c`: every
parameter, call result and loop state pinned; `strict`, the narrower rules of the compiler); with consumed parameters and the transfer
of ownership through calls (`L.5d`: a parameter the body stores into is *consumed*, a
crate-wide fixpoint; at a call, an argument for a consumed parameter is transferred when
it is owned and dead after the call, otherwise copied there; the result of a call is owned
when no live variable references what the callee received); with the state of a loop
owned across the iterations (`L.5e`: a fixpoint over the body). -/

namespace Aeneas.Deep.CompileLOwn

open Aeneas.Std Aeneas.Deep.IR Aeneas.Deep.Compile
open CPrint (AnyDeep ctorName funName)

/-! ## Abstract values -/

def union (a b : List Nat) : List Nat := a ++ b.filter (!a.contains ·)

/-- The blocks a value may reference: a value without structure (`leaf`): its roots and,
for a container, the root of its own block when known (`outer`); a tuple or a structure,
by component (`node`; `alt` for a `ControlFlow`, whose two payloads are alternatives and
never coexist); the backward function of a borrow, by the container it captured (`fn`;
`back` for `as_mut_slice`, whose application selects and does not store). The root `0`
stands for blocks of unknown origin. -/
inductive AV where
  | leaf (roots : List Nat) (outer : Option Nat)
  | node (cs : List AV) (alt : Bool)
  | fn (c : AV) (back : Bool)
  deriving Inhabited

def AV.flat : AV := .leaf [] none

partial def AV.roots : AV → List Nat
  | .leaf rs _ => rs
  | .node cs _ => cs.foldl (fun acc c => union acc c.roots) []
  | .fn c _ => c.roots

def AV.isFlat (a : AV) : Bool := a.roots.isEmpty

/-- Either of two values (the branches of a conditional). A value without blocks is
neutral: the unused payload of a `ControlFlow`, or an empty vector. -/
partial def AV.join (a b : AV) : AV :=
  if a.isFlat then b else if b.isFlat then a else
  match a, b with
  | .leaf r₁ o₁, .leaf r₂ o₂ => .leaf (union r₁ r₂) (if o₁ == o₂ then o₁ else none)
  | .node c₁ a₁, .node c₂ a₂ =>
    if c₁.length == c₂.length then .node ((c₁.zip c₂).map fun (x, y) => x.join y) (a₁ && a₂)
    else .leaf (union a.roots b.roots) none
  | _, _ => .leaf (union a.roots b.roots) none

/-- The component `i` (all the roots, when the value has no structure) -/
def AV.proj (a : AV) (i : Nat) : AV :=
  match a with
  | .node cs _ => cs.getD i (.leaf a.roots none)
  | _ => .leaf a.roots none

/-- The roots of the elements of a container: its roots but its own block -/
def AV.inner : AV → List Nat
  | .leaf rs (some r) => rs.erase r
  | a => a.roots

partial def AV.addRoots (rs : List Nat) : AV → AV
  | .leaf r o => .leaf (union r rs) o
  | .node cs a => .node (cs.map (AV.addRoots rs)) a
  | .fn c b => .fn (c.addRoots rs) b

partial def AV.leaves : AV → List AV
  | .node cs _ => cs.flatMap AV.leaves
  | a => [a]

/-- The roots of the leaves mapped (the blocks dropped) -/
partial def AV.mapRoots (f : List Nat → List Nat) : AV → AV
  | .leaf rs _ => .leaf (f rs) none
  | .node cs a => .node (cs.map (AV.mapRoots f)) a
  | .fn c b => .fn (c.mapRoots f) b

partial def AV.beq : AV → AV → Bool
  | .leaf r₁ o₁, .leaf r₂ o₂ => r₁ == r₂ && o₁ == o₂
  | .node c₁ a₁, .node c₂ a₂ => a₁ == a₂ && c₁.length == c₂.length && (c₁.zip c₂).all fun (a, b) => a.beq b
  | .fn c₁ b₁, .fn c₂ b₂ => c₁.beq c₂ && b₁ == b₂
  | _, _ => false

instance : BEq AV := ⟨AV.beq⟩

/-- Add to the leaves of `t` the roots `f is` of the corresponding parts of `s`, a value of
the same type whose roots are indices (a part without structure: all its indices) -/
partial def AV.alignAdd (f : List Nat → List Nat) : AV → AV → AV
  | .node ts a, .node ss b =>
    if ts.length == ss.length then .node ((ts.zip ss).map fun (t, s) => AV.alignAdd f t s) a
    else (AV.node ts a).addRoots (f (AV.node ss b).roots)
  | t, s => t.addRoots (f s.roots)

/-- The containers of a value are in distinct blocks (the alternatives apart) -/
partial def AV.distinct : AV → Bool
  | .node cs alt => cs.all AV.distinct && (alt ||
      (List.range cs.length).all fun i => (List.range cs.length).all fun j =>
        i ≥ j || !((cs.getD i .flat).roots.any ((cs.getD j .flat).roots.contains ·)))
  | _ => true

/-- Replace the leaves, in order -/
partial def AV.mapLeaves (f : Nat → AV → AV) (a : AV) (i : Nat := 0) : AV × Nat :=
  match a with
  | .node cs alt =>
    let (cs', j) := cs.foldl (fun (acc, j) c => let (c', j') := AV.mapLeaves f c j; (acc ++ [c'], j')) ([], i)
    (.node cs' alt, j)
  | l => (f i l, i + 1)

/-! ## The analysis -/

/-- What the body may assume: the steps of phase L.5 it measures -/
structure Mode where
  /-- The parameters the body stores into are consumed (L.5d) -/
  params : Bool := false
  /-- The ownership passes through calls (L.5d) -/
  calls : Bool := false
  /-- The state of a loop is owned across the iterations (L.5e) -/
  loops : Bool := false
  /-- The rules the compiler of phase L.5c proves: in place only for an `arrayUpdate`
  statement of a chain of bindings (not in a branch, a loop or after a borrow), on an array
  of scalars which is the result of a store; binding another value with blocks demotes
  every owned block -/
  strict : Bool := false
  /-- (strict) the owned block passes into the branches of `if` and `match` -/
  branches : Bool := false

inductive Decision where
  | inPlace
  | copy (why : String)
  deriving BEq, Inhabited

/-- A store (`kind`: the primitive, `setter` for the backward function of a borrow, `call`
for the argument of a consumed parameter, `loopEntry` for the initial state of a loop
whose blocks the body stores into) and its decision -/
structure Site where
  kind : String
  decision : Decision
  /-- The callee and the index of the argument, for a call -/
  callee : String := ""
  arg : Nat := 0

/-- What a function's callers know of it: the parameters it consumes, those whose blocks
its result may reference (`aliases`; and by component of the result, `shape`, a value whose
roots are the indices of the parameters), and whether the containers of its result are in
distinct blocks -/
structure Summ where
  consumed : List Nat := []
  aliases : List Nat := []
  shape : AV := .flat
  distinct : Bool := false
  deriving BEq

structure St where
  fresh : Nat := 1
  /-- The roots the body does not own, and why -/
  pinned : List (Nat × String) := []
  /-- The roots of the parameters, with their index -/
  paramRoots : List (Nat × Nat) := []
  sites : Array Site := #[]
  /-- The parameters stored into in place, or transferred to a consumed parameter -/
  consumed : List Nat := []
  /-- The roots stored into in place, or transferred -/
  used : List Nat := []
  /-- Inside a branch, a loop or the continuation of a borrow (strict) -/
  nested : Nat := 0
  /-- At an `arrayUpdate` statement (strict) -/
  atStore : Bool := false
  strictMode : Bool := false
  strictBranches : Bool := false
  strictCalls : Bool := false
  strictLoops : Bool := false

abbrev M := StateM St

def freshRoot : M Nat := modifyGet fun s => (s.fresh, { s with fresh := s.fresh + 1 })

def pinnedRoot (why : String) : M Nat := do
  let r ← freshRoot
  modify fun s => { s with pinned := (r, why) :: s.pinned }
  pure r

def record (kind : String) (d : Decision) (callee : String := "") (arg : Nat := 0) : M Unit :=
  modify fun s => { s with sites := s.sites.push ⟨kind, d, callee, arg⟩ }

/-- A write into (or a transfer of) the block `r`, not pinned: a parameter's, then consumed -/
def consume (r : Nat) : M Unit :=
  modify fun s =>
    if s.pinned.any (·.1 == r) then s else
    let s := if s.used.contains r then s else { s with used := r :: s.used }
    match s.paramRoots.lookup r with
    | some i => if s.consumed.contains i then s else { s with consumed := i :: s.consumed }
    | none => s

/-- The blocks of the containers of a value (those a store or a transfer writes) -/
def AV.outers (a : AV) : List Nat :=
  a.leaves.flatMap fun l => match l with
    | .leaf _ (some r) => [r]
    | l => l.roots

def down (n : Nat) (xs : List Nat) : List Nat := xs.filterMap fun i => if i < n then none else some (i - n)
def up (n : Nat) (xs : List Nat) : List Nat := xs.map (· + n)

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalNames G N] {σ : TyEnv}

/-! ### The variables read -/

mutual
  /-- The occurrences of the variables in an expression, with their multiplicity -/
  partial def occE {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → List Nat
    | .var v => [v.toNat]
    | .appVar f a => f.toNat :: occE a
    | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => []
    | .scalarBitop _ _ a b | .boolBinop _ a b | .bne (inst := _) a b => occE a ++ occE b
    | .bitNot _ a | .cast _ _ a | .castFromBool _ a | .boolNot a => occE a
    | .decide c => occC c
    | .ite c t e => occC c ++ occE t ++ occE e
    | .tuple es => occEs es
    | .array _ _ _ es => occEs es
    | .ctor _ _ (elim := _) (inst := _) _ _ _ _ args => occEs args
    | .proj _ _ (elim := _) (inst := _) _ _ _ _ e => occE e
    | .global .. => []
    | .call _ _ _ _ _ _ _ args => occEs args
    | .continue_ _ _ e | .break_ _ _ e => occE e

  partial def occEs {Γ : List (Ty N)} {tys : List (Ty N)} : IExprs N F G σ Γ tys → List Nat
    | .nil => []
    | .cons e es => occE e ++ occEs es

  partial def occC {Γ : List (Ty N)} : ICond N F G σ Γ → List Nat
    | .bool b => occE b
    | .not c => occC c
    | .eq (inst := _) a b | .lt (ord := _) (inst := _) a b | .le (ord := _) (inst := _) a b
    | .gt (ord := _) (inst := _) a b | .ge (ord := _) (inst := _) a b => occE a ++ occE b
end

mutual
  /-- The free variables of a statement (in its context), with multiplicity -/
  partial def fvS {Γ : List (Ty N)} {τ : Ty N} : Stmt N F G σ Γ τ → List Nat
    | .pure e | .ret e => occE e
    | .fail _ _ => []
    | .letVal (Δ := Δ) e _ k => occE e ++ down Δ.length (fvS k)
    | .letStmt (Δ := Δ) s _ k | .bindStmt (Δ := Δ) s _ k => fvS s ++ down Δ.length (fvS k)
    | .call _ _ _ _ _ _ _ args => occEs args
    | .global .. => []
    | .scalarBinop _ _ a b => occE a ++ occE b
    | .neg _ a => occE a
    | .assert c => occC c
    | .ite c t e => occC c ++ fvS t ++ fvS e
    | .switch _ (inst := _) _ _ _ _ scrut brs => occE scrut ++ fvB brs
    | .loop (Δ := Δ) _ init body => occE init ++ down Δ.length (fvS body)
    | .borrow (Δ := Δ) _ _ _ _ _ _ args _ k => occEs args ++ down Δ.length (fvS k)

  partial def fvB {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} :
      SBranches N F G σ Γ shape τ → List Nat
    | .nil => []
    | .cons (Δ := Δ) b bs => down Δ.length (fvS b) ++ fvB bs
end

/-- The variable a container expression reads, through projections -/
partial def pathVar {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → Option Nat
  | .var v => some v.toNat
  | .proj _ _ (elim := _) (inst := _) _ _ _ _ e => pathVar e
  | _ => none

def pathVars {Γ : List (Ty N)} {tys : List (Ty N)} : IExprs N F G σ Γ tys → List (Option Nat)
  | .nil => []
  | .cons e es => pathVar e :: pathVars es

end

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalNames G N] [Repr N] [Repr F] {σ : TyEnv}
  (mode : Mode) (resolve : Ty N → Ty N) (resolveC : CArg → CArg) (summ : String → Option Summ)

/-- May a value of this type reference a block of the arena? -/
partial def hasBlock (fuel : Nat) (t : Ty N) : Bool :=
  match resolve t with
  | .var _ | .array .. | .slice _ | .arrow .. => true
  | .adt (.builtin .vec) _ _ | .adt (.builtin .sliceIter) _ _ => true
  | .tuple tys => tys.any (hasBlock fuel)
  | .controlFlow a b => hasBlock fuel a || hasBlock fuel b
  | .result τ => hasBlock fuel τ
  | .adt (.builtin _) targs _ => targs.any (hasBlock fuel)
  | .adt T targs cargs =>
    fuel > 0 && (TypeRef.variants T).any (·.any fun f => hasBlock (fuel - 1) (subst targs cargs f))
  | _ => false

def containerAV (mk mkInner : M Nat) (elem : Ty N) : M AV := do
  let r ← mk
  let inner ← if hasBlock resolve 8 elem then pure [← mkInner] else pure []
  pure (.leaf (r :: inner) (some r))

/-- A value of a type, the blocks of its containers drawn from `mk`, the others (the blocks
of their elements, the blocks of an enumeration) from `mkInner` -/
partial def avOfTy (mk : M Nat) (fuel : Nat) (t : Ty N) (mkInner : M Nat := mk) : M AV := do
  let t := resolve t
  if !hasBlock resolve 8 t then return .flat
  match t with
  | .array τ _ | .slice τ => containerAV resolve mk mkInner τ
  | .adt (.builtin .vec) targs _ | .adt (.builtin .sliceIter) targs _ =>
    containerAV resolve mk mkInner (targs.headD .unit)
  | .tuple tys => return .node (← tys.mapM fun t => avOfTy mk fuel t mkInner) false
  | .controlFlow a b => return .node [← avOfTy mk fuel a mkInner, ← avOfTy mk fuel b mkInner] true
  | .result τ => avOfTy mk fuel τ mkInner
  | .adt T targs cargs =>
    match TypeRef.variants T with
    | [fs] =>
      if fuel > 0 then
        return .node (← fs.mapM fun f => avOfTy mk (fuel - 1) (subst targs cargs f) mkInner) false
      else return .leaf [← mkInner] none
    | _ => return .leaf [← mkInner] none
  | _ => return .leaf [← mkInner] none

/-- Is the block `r` referenced by no live variable but `v`? (`none`, or why not) -/
def ownedAt (ctx : List AV) (others : List Nat) (v : Option Nat) (r : Nat) : M (Option String) := do
  if (← get).strictMode && (← get).nested > 0 then return some "nested"
  if r == 0 then return some "shared"
  if let some why := (← get).pinned.lookup r then return some why
  if others.any (fun w => some w != v && ((ctx[w]?.map fun a => a.roots.contains r).getD false)) then
    return some "aliased"
  return none

/-- A store into the container `c` read through the variable `v`, of the value `x`: in
place when `v` is dead after and the block owned, else a copy -/
def storeAt (kind : String) (ctx : List AV) (others : List Nat) (v : Option Nat) (c x : AV) : M AV := do
  let copy (why : String) : M AV := do
    record kind (.copy why)
    let st ← get
    -- (strict: only the result of an `arrayUpdate` statement is owned)
    let r ← if st.strictMode then
        if kind == "arrayUpdate" && st.atStore then freshRoot
        else pinnedRoot "not a chain store"
      else freshRoot
    pure (.leaf (r :: union c.inner x.roots) (some r))
  let st ← get
  if st.strictMode && !(kind == "arrayUpdate" && st.atStore) then copy "not a chain store" else
  if st.strictMode && !c.inner.isEmpty then copy "nested elements" else
  match v with
  | none => copy "not a variable"
  | some w =>
    if others.count w != 1 then copy "live after"
    else match c with
      | .leaf rs (some r) =>
        match ← ownedAt ctx others v r with
        | some why => copy why
        | none => do
          record kind .inPlace
          consume r
          pure (.leaf (union rs x.roots) (some r))
      | _ => copy "unknown block"

/-- Is the argument `a`, read through `v`, owned by the caller and dead after the call: the
blocks of its containers (a callee writes those only, the blocks of their elements stay
pinned in it) owned, and not among the blocks of the arguments before (`seen`)? -/
def exclusive (ctx : List AV) (others : List Nat) (v : Option Nat) (a : AV) (seen : List Nat) : M Bool := do
  let some w := v | return false
  if others.count w != 1 then return false
  for l in a.leaves do
    let rs := match l with
      | .leaf _ (some r) => [r]
      | l => l.roots
    for r in rs do
      if seen.contains r then return false
      if (← ownedAt ctx others v r).isSome then return false
  return true

/-- The instance name of a call, as the compiler names it -/
def instName (fn : F) (targs : List (Ty N)) (cargs : List CArg) : String :=
  funName (ctorName fn) (targs.map resolve) (cargs.map resolveC)

/-- A call of a crate function on the arguments `args` (read through variables, and their
values), by the summary of the callee (none known: it may return any argument) -/
def callAV (ctx : List AV) (others : List Nat) (name : String) (output : Ty N)
    (args : List (Option Nat × AV)) : M AV := do
  let sm := summ name
  let aliases := match sm with
    | some s => s.aliases
    | none => List.range args.length
  let consumed := (sm.map (·.consumed)).getD []
  let aliasRoots := (List.range args.length).foldl (fun acc i =>
    if aliases.contains i then union acc (args.getD i (none, .flat)).2.roots else acc) []
  -- the roots of the arguments a component of the result may reference
  let withArgs (av : AV) : AV := match sm with
    | some s => av.alignAdd (fun is => is.foldl (fun acc i => union acc (args.getD i (none, .flat)).2.roots) []) s.shape
    | none => av.addRoots aliasRoots
  if !mode.calls then
    let rp ← pinnedRoot "call result"
    return withArgs (← avOfTy resolve (pure rp) 8 output)
  -- the arguments of consumed parameters are transferred, or copied; the result is owned
  -- when no live variable references the arguments it may return
  let mut owned := true
  let mut seen : List Nat := []
  for h : i in [0:args.length] do
    let (v, a) := args[i]
    if a.isFlat then continue
    let excl ← exclusive ctx others v a seen
    seen := union seen a.roots
    if consumed.contains i then
      if excl then
        record "call" .inPlace name i
        for r in a.outers do consume r
      else record "call" (.copy "argument not owned") name i
    else if aliases.contains i && !excl then owned := false
  if !owned then
    let rp ← pinnedRoot "call result"
    return withArgs (← avOfTy resolve (pure rp) 8 output)
  if (sm.map (·.distinct)).getD false then
    return withArgs (← avOfTy resolve freshRoot 8 output)
  let r ← freshRoot
  return withArgs (← avOfTy resolve (pure r) 8 output)

/-- A global: a function of the crate without arguments, whose value is fresh (L.5d) -/
def globalAV (τ : Ty N) : M AV := do
  let r ← if mode.calls then freshRoot else pinnedRoot "global"
  avOfTy resolve (pure r) 8 τ

/-- A primitive -/
def primAV (ctx : List AV) (others : List Nat) (p : Prim) (args : List (Option Nat × AV)) : M AV := do
  let arg (i : Nat) : AV := (args.getD i (none, .flat)).2
  let all := args.foldl (fun acc (_, a) => union acc a.roots) []
  match p with
  | .arrayUpdate => storeAt "arrayUpdate" ctx others (args.getD 0 (none, .flat)).1 (arg 0) (arg 2)
  | .sliceUpdate => storeAt "sliceUpdate" ctx others (args.getD 0 (none, .flat)).1 (arg 0) (arg 2)
  | .vecPush => do
    -- in place needs a capacity word in the representation of a vector (not in phase L.5)
    record "vecPush" (.copy "push")
    let r ← freshRoot
    pure (.leaf (r :: union (arg 0).inner (arg 1).roots) (some r))
  | .arrayRepeat => do
    let r ← if (← get).strictMode then pinnedRoot "fresh, not a store" else freshRoot
    pure (.leaf (r :: (arg 0).roots) (some r))
  | .arrayIndex | .sliceIndex | .vecIndex => pure (.leaf (arg 0).inner none)
  | .arrayToSlice | .sliceIter | .sliceIntoIter | .arrayIntoIter | .lift => pure (arg 0)
  | _ => pure (.leaf all none)

/-- A value of an enumeration: its roots, the block of its container field when it has
exactly one -/
def enumAV (avs : List AV) : AV :=
  let blocks := avs.filter (!·.isFlat)
  let outer := match blocks with
    | [.leaf _ o] => o
    | _ => none
  .leaf (avs.foldl (fun acc a => union acc a.roots) []) outer

mutual
  /-- Bind the variables of a pattern; the components without blocks are flat -/
  partial def bindPat : {α : Ty N} → {Δ : List (Ty N)} → Pat N α Δ → AV → List AV
    | α, _, .var, a => [if hasBlock resolve 8 α then a else .flat]
    | _, _, .ignore, _ => []
    | _, _, .tuple ps, a => bindPats ps a 0

  partial def bindPats : {tys : List (Ty N)} → {Δ : List (Ty N)} → Pats N tys Δ → AV → Nat → List AV
    | _, _, .nil, _, _ => []
    | _, _, .cons p ps, a, i => bindPat p (a.proj i) ++ bindPats ps a (i + 1)
end

mutual
  /-- The value of an expression, its stores decided; `others` are the occurrences of the
  variables live around it: in the statement it belongs to, and after -/
  partial def expr {Γ : List (Ty N)} {τ : Ty N} (ctx : List AV) (others : List Nat)
      (e : IExpr N F G σ Γ τ) : M AV := do
    let a ← exprCore ctx others e
    pure (if hasBlock resolve 8 τ then a else .flat)

  partial def exprCore {Γ : List (Ty N)} {τ : Ty N} (ctx : List AV) (others : List Nat) :
      IExpr N F G σ Γ τ → M AV
    | .var v => pure (ctx.getD v.toNat (.leaf [0] none))
    | .appVar f a => do
      let x ← expr ctx others a
      match ctx[f.toNat]? with
      | some (.fn c true) => pure (c.join x)
      | some (.fn c false) => storeAt "setter" ctx others (some f.toNat) c x
      | _ => pure (.leaf (0 :: x.roots) none)
    | .uscalarLit .. | .iscalarLit .. | .boolLit _ | .unitLit => pure .flat
    | .scalarBitop _ _ a b | .boolBinop _ a b | .bne (inst := _) a b => do
      let _ ← expr ctx others a
      let _ ← expr ctx others b
      pure .flat
    | .bitNot _ a | .cast _ _ a | .castFromBool _ a | .boolNot a => do
      let _ ← expr ctx others a
      pure .flat
    | .decide c => do cond ctx others c; pure .flat
    | .ite c t e => do
      cond ctx others c
      let a ← expr ctx others t
      let b ← expr ctx others e
      pure (a.join b)
    | .tuple es => do pure (.node (← exprs ctx others es) false)
    | .array _ _ _ es => do
      let avs ← exprs ctx others es
      let r ← if (← get).strictMode then pinnedRoot "fresh, not a store" else freshRoot
      pure (.leaf (r :: avs.foldl (fun acc a => union acc a.roots) []) (some r))
    | .ctor T _ (elim := _) (inst := _) _ _ _ _ args => do
      let avs ← exprs ctx others args
      pure (if (TypeRef.variants T).length == 1 then .node avs false else enumAV avs)
    | .proj _ f (elim := _) (inst := _) _ _ _ _ e => do pure ((← expr ctx others e).proj f)
    | .global _ _ _ τ _ => globalAV mode resolve τ
    | .call f targs cargs _ output _ _ args => do
      let avs ← exprs ctx others args
      let vs := (pathVars args).zip avs
      match f with
      | .crate fn => callAV mode resolve summ ctx others (instName resolve resolveC fn targs cargs) output vs
      | .prim p => primAV ctx others p vs
    | .continue_ _ _ e => do pure (.node [← expr ctx others e, .flat] true)
    | .break_ _ _ e => do pure (.node [.flat, ← expr ctx others e] true)

  partial def exprs {Γ : List (Ty N)} {tys : List (Ty N)} (ctx : List AV) (others : List Nat) :
      IExprs N F G σ Γ tys → M (List AV)
    | .nil => pure []
    | .cons e es => do
      let a ← expr ctx others e
      pure (a :: (← exprs ctx others es))

  partial def cond {Γ : List (Ty N)} (ctx : List AV) (others : List Nat) : ICond N F G σ Γ → M Unit
    | .bool b => do let _ ← expr ctx others b
    | .not c => cond ctx others c
    | .eq (inst := _) a b | .lt (ord := _) (inst := _) a b | .le (ord := _) (inst := _) a b
    | .gt (ord := _) (inst := _) a b | .ge (ord := _) (inst := _) a b => do
      let _ ← expr ctx others a
      let _ ← expr ctx others b
end

/-- Inside a branch, a loop or the continuation of a borrow -/
def nest {α : Type} (m : M α) : M α := do
  modify fun st => { st with nested := st.nested + 1 }
  let a ← m
  modify fun st => { st with nested := st.nested - 1 }
  pure a

/-- Binding a value with blocks which is not the result of a store demotes every owned
block (strict) -/
def demote (ctx : List AV) (a : AV) (store : Bool) : M Unit := do
  if (← get).strictMode && !store && !a.isFlat then
    for av in ctx do
      for r in av.roots do
        if !(← get).pinned.any (·.1 == r) then
          modify fun st => { st with pinned := (r, "demoted") :: st.pinned }

/-- An `arrayUpdate` statement -/
def isStore {Γ : List (Ty N)} {τ : Ty N} : Stmt N F G σ Γ τ → Bool
  | .call (.prim .arrayUpdate) .. => true
  | _ => false

/-- A call of a crate function (strict with calls: its result is described by the summary
of the callee, no need to demote) -/
def isCrateCall {Γ : List (Ty N)} {τ : Ty N} : Stmt N F G σ Γ τ → Bool
  | .call (.crate _) .. => true
  | _ => false

/-- A branch (strict: nested unless the owned block passes into branches) -/
def nestB {α : Type} (m : M α) : M α := do
  if (← get).strictBranches then m else nest m

/-- A loop body (strict: nested unless loop states are owned) -/
def nestL {α : Type} (m : M α) : M α := do
  if (← get).strictLoops then m else nest m

/-- Is the leaf `l` of the state `s` of a loop owned: its block known, not pinned, in no
other leaf, referenced by no variable of `live`? -/
def stateOwned (ctx : List AV) (live : List Nat) (s : AV) (l : AV) : M Bool := do
  match l with
  | .leaf _ (some r) =>
    if (s.leaves.filter fun l' => l'.roots.contains r).length != 1 then return false
    return (← ownedAt ctx live none r).isNone
  | l => return l.isFlat

mutual
  /-- The value of a statement, its stores decided; `after` are the occurrences of the
  variables read after it -/
  partial def stmt {Γ : List (Ty N)} {τ : Ty N} (ctx : List AV) (after : List Nat) :
      Stmt N F G σ Γ τ → M AV
    | .pure e | .ret e => expr mode resolve resolveC summ ctx (occE e ++ after) e
    | .fail _ _ => pure .flat
    | .letVal (Δ := Δ) e p k => do
      let a ← expr mode resolve resolveC summ ctx (occE e ++ down Δ.length (fvS k) ++ after) e
      demote ctx a false
      stmt (bindPat resolve p a ++ ctx) (up Δ.length after) k
    | .letStmt (Δ := Δ) s p k | .bindStmt (Δ := Δ) s p k => do
      let a ← stmt ctx (down Δ.length (fvS k) ++ after) s
      demote ctx a (isStore s || ((← get).strictCalls && isCrateCall s))
      stmt (bindPat resolve p a ++ ctx) (up Δ.length after) k
    | .call f targs cargs _ τ _ _ args => do
      let others := occEs args ++ after
      let avs ← exprs mode resolve resolveC summ ctx others args
      let vs := (pathVars args).zip avs
      let a ← match f with
        | .crate fn => callAV mode resolve summ ctx others (instName resolve resolveC fn targs cargs) τ vs
        | .prim p => do
          modify fun st => { st with atStore := true }
          let a ← primAV ctx others p vs
          modify fun st => { st with atStore := false }
          pure a
      pure (if hasBlock resolve 8 τ then a else .flat)
    | .global _ _ _ τ _ => globalAV mode resolve τ
    | .scalarBinop _ _ a b => do
      let others := occE a ++ occE b ++ after
      let _ ← expr mode resolve resolveC summ ctx others a
      let _ ← expr mode resolve resolveC summ ctx others b
      pure .flat
    | .neg _ a => do
      let _ ← expr mode resolve resolveC summ ctx (occE a ++ after) a
      pure .flat
    | .assert c => do
      cond mode resolve resolveC summ ctx (occC c ++ after) c
      pure .flat
    | .ite c t e => do
      cond mode resolve resolveC summ ctx (occC c ++ fvS t ++ fvS e ++ after) c
      let a ← nestB (stmt ctx after t)
      let b ← nestB (stmt ctx after e)
      pure (a.join b)
    | .switch T (inst := _) _ _ _ _ scrut brs => do
      let a ← expr mode resolve resolveC summ ctx (occE scrut ++ fvB brs ++ after) scrut
      nestB (branches ctx after a ((TypeRef.variants T).length == 1) brs)
    | .loop (Δ := Δ) p init body => do
      let n := Δ.length
      let fb := fvS body
      let a₀ ← expr mode resolve resolveC summ ctx (occE init ++ down n fb ++ after) init
      -- live in every iteration: the variables of the body outside the state, and after
      let afterB := fb.filter (· ≥ n) ++ up n after
      let live := down n fb ++ after
      -- the roots before the loop; the blocks allocated by an iteration are the state's in
      -- the next one
      let base := (← get).fresh
      let ls₀ := a₀.leaves
      let entry ← ls₀.mapM fun l => stateOwned ctx live a₀ l
      -- the state: a leaf owned across the iterations (L.5e) is a block of the loop, the
      -- others are pinned; the roots it may reference from before the loop, a fixpoint
      let mut owned : List Bool := ls₀.map fun l => mode.loops && !l.isFlat
      let mut extra : List (List Nat) := ls₀.map fun _ => []
      let mut res : AV := .flat
      for _ in [0:4 * ls₀.length + 8] do
        let saved ← get
        let mut leaves : List AV := []
        let mut stateRoots : List (Option Nat) := []
        for ((l, o), x) in (ls₀.zip owned).zip extra do
          if l.isFlat && x.isEmpty then
            leaves := leaves ++ [l]
            stateRoots := stateRoots ++ [none]
          else
            -- an owned state is in its own block (the initial value's, exclusive, or a copy
            -- of it at the entry), sharing the blocks of its elements
            let r ← if o then freshRoot else pinnedRoot "loop state"
            leaves := leaves ++ [.leaf (r :: union (if o then l.inner else l.roots) x) (some r)]
            stateRoots := stateRoots ++ [some r]
        let sa := (a₀.mapLeaves fun i _ => leaves.getD i .flat).1
        let ctxB := bindPat resolve p sa ++ ctx
        let rb ← nestL (stmt ctxB afterB body)
        res := rb.proj 1
        let cont := rb.proj 0
        let cls := cont.leaves
        let same := cls.length == ls₀.length
        let extra' := if same then (extra.zip cls).map fun (x, c) => union x (c.roots.filter (· < base))
          else extra.map fun x => union x (cont.roots.filter (· < base))
        let owned' ← if !mode.loops then pure owned
          else if !same then pure (owned.map fun _ => false)
          else (cls.zip owned).mapM fun (c, o) => if o then stateOwned ctxB afterB cont c else pure false
        if owned' == owned && extra'.map (·.length) == extra.map (·.length) then
          -- an owned state the body uses in place: the initial value's blocks when they are
          -- exclusive, otherwise a copy at the entry
          let used := (← get).used
          for ((l, e), (o, r)) in (ls₀.zip entry).zip (owned.zip stateRoots) do
            if let some r := r then
              if o && used.contains r then
                if e then for r' in l.outers do consume r'
                else record "loopEntry" (.copy "initial state not owned")
          break
        -- analyse again, the decisions of this round discarded
        set { (← get) with sites := saved.sites, consumed := saved.consumed, used := saved.used }
        owned := owned'
        extra := extra'
      pure res
    | .borrow (Δ := Δ) m _ _ _ _ _ args p k => do
      let others := occEs args ++ down Δ.length (fvS k) ++ after
      let avs ← exprs mode resolve resolveC summ ctx others args
      let c := avs.headD .flat
      -- the element (copied out of the block) and the backward function, which captures
      -- the container; for `as_mut_slice`, a view of the array and its writing back
      let pair : AV := match m with
        | .arraySlice | .arraySubslice => .node [c, .fn c true] false
        | _ => .node [.leaf c.inner none, .fn c false] false
      nest (stmt (bindPat resolve p pair ++ ctx) (up Δ.length after) k)

  partial def branches {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N}
      (ctx : List AV) (after : List Nat) (a : AV) (single : Bool) :
      SBranches N F G σ Γ shape τ → M AV
    | .nil => pure .flat
    | .cons (Δ := Δ) b bs => do
      let fields := (List.range Δ.length).map fun i =>
        if single then a.proj i
        else .leaf a.roots (match a with | .leaf _ o => o | _ => none)
      let fields := (Δ.zip fields).map fun (t, f) => if hasBlock resolve 8 t then f else .flat
      let r₁ ← stmt (fields ++ ctx) (up Δ.length after) b
      let r₂ ← branches ctx after a single bs
      pure (r₁.join r₂)
end

/-- The stores of the body of an instance, and its summary; the parameters `refused` are
not consumed -/
def analyze {Γ : List (Ty N)} {τ : Ty N} (refused : Nat → Bool) (s : Stmt N F G σ Γ τ) : Array Site × Summ :=
  let run : M AV := do
    modify fun st => { st with strictMode := mode.strict, strictBranches := mode.branches }
    modify fun st => { st with strictCalls := mode.calls, strictLoops := mode.loops }
    let mut ctx : List AV := []
    for h : i in [0:Γ.length] do
      let mk : M Nat := do
        let r ← freshRoot
        modify fun st => { st with
          paramRoots := (r, i) :: st.paramRoots,
          pinned := if mode.params && !refused i then st.pinned else (r, "parameter") :: st.pinned }
        pure r
      -- the blocks of the elements of a consumed parameter are not the function's
      let mkInner : M Nat := do
        let r ← pinnedRoot "parameter element"
        modify fun st => { st with paramRoots := (r, i) :: st.paramRoots }
        pure r
      -- the first parameter is the variable `0`
      ctx := ctx ++ [← avOfTy resolve mk 8 Γ[i] mkInner]
    stmt mode resolve resolveC summ ctx [] s
  let (res, st) := run.run {}
  let params (rs : List Nat) : List Nat := if rs.contains 0 then List.range Γ.length
    else ((rs.filterMap fun r => st.paramRoots.lookup r).eraseDups).mergeSort
  let aliases := params res.roots
  let shape := res.mapRoots params
  -- distinct: the containers of the result have known blocks, which no two coexisting
  -- components share
  let distinct := res.leaves.all (fun l => match l with | .leaf _ (some _) => true | l => l.isFlat) &&
    (res.mapRoots fun rs => rs.filter fun r => (st.paramRoots.lookup r).isNone).distinct
  (st.sites, { consumed := st.consumed.mergeSort, aliases, shape, distinct })

end

/-! ## The crate -/

section
variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
  [DecidableEq N]

/-- The IR of a compiled instance -/
structure Inst (N F G : Type) [TypeNames N] [FunSigs F N] [GlobalNames G N] where
  name : String
  resolve : Ty N → Ty N
  resolveC : CArg → CArg
  σ : TyEnv
  Γ : List (Ty N)
  τ : Ty N
  s : Stmt N F G σ Γ τ

/-- The IR of the instances compiled to L -/
def instances (fns : List (AnyDeep N F G)) (insts : List (String × String × List (Ty N) × List CArg)) :
    List (Inst N F G) :=
  insts.filterMap fun (name, base, targs, cargs) => do
    let f ← fns.find? (·.name == base)
    match compile f.e with
    | .ok s => some { name, resolve := subst targs cargs, resolveC := substCArg cargs, σ := f.σ, Γ := f.Γ, τ := f.τ, s }
    | .error _ => none

/-- The decisions over the instances, with their summaries: a fixpoint over the call graph,
each instance analysed with the summaries known so far, callees first (the reverse of the
order of the compiler's worklist; the graph is not recursive). A parameter is consumed only
when a call transfers an argument to it: otherwise its callers would copy, where the
function copies once (refused, then the fixpoint again, from the summaries reached) -/
partial def analyzeAll (mode : Mode) (is : List (Inst N F G)) : List (String × Array Site × Summ) := Id.run do
  let order := is.reverse
  let mut refused : Std.HashSet (String × Nat) := {}
  let mut table : Std.HashMap String Summ := {}
  let mut out : List (String × Array Site × Summ) := []
  -- (a parameter refused is pinned, so no longer consumed: the rounds are bounded by the
  -- parameters; on dalek, three rounds of two or three passes)
  for _ in [0:64] do
    -- the summaries, to a fixpoint
    for _ in [0:64] do
      let mut changed := false
      let mut acc := []
      for i in order do
        let (sites, sm) := analyze mode i.resolve i.resolveC (fun n => table[n]?) (fun j => refused.contains (i.name, j)) i.s
        if table[i.name]? != some sm then
          changed := true
          table := table.insert i.name sm
        acc := (i.name, sites, sm) :: acc
      out := acc
      if !changed then break
    if !mode.params then break
    let mut transferred : Std.HashSet (String × Nat) := {}
    for (_, ss, _) in out do
      for st in ss do
        if st.kind == "call" && st.decision == .inPlace then transferred := transferred.insert (st.callee, st.arg)
    let more := out.flatMap fun (n, _, sm) =>
      (sm.consumed.filter fun j => !transferred.contains (n, j)).map fun j => (n, j)
    if more.isEmpty then break
    refused := more.foldl (fun acc x => acc.insert x) refused
  pure out

/-- The counts of a configuration: the stores in place by kind, and in the loops (the
loop functions and their bodies, by name), the copies by reason, the transfers and copies
at the calls and at the entries of the loops, the consumed parameters -/
def summary (label : String) (out : List (String × Array Site × Summ)) : String := Id.run do
  let kinds := ["setter", "arrayUpdate", "sliceUpdate", "vecPush"]
  let sites := out.flatMap fun (_, ss, _) => ss.toList
  let stores := sites.filter (kinds.contains ·.kind)
  let inPlace := stores.filter (·.decision == .inPlace)
  let loopStores := (out.filter fun (n, _, _) => (n.splitOn "_loop").length > 1).flatMap fun (_, ss, _) =>
    ss.toList.filter (kinds.contains ·.kind)
  let byKind := kinds.filterMap fun k =>
    let ks := stores.filter (·.kind == k)
    if ks.isEmpty then none
    else some s!"{k} {(ks.filter (·.decision == .inPlace)).length}/{ks.length}"
  let mut reasons : List (String × Nat) := []
  for s in stores do
    if let .copy why := s.decision then
      reasons := match reasons.lookup why with
        | some n => (reasons.filter (·.1 != why)) ++ [(why, n + 1)]
        | none => reasons ++ [(why, 1)]
  let reasonText := if reasons.isEmpty then "none" else ", ".intercalate (reasons.map fun (w, n) => s!"{w} {n}")
  let calls := sites.filter (·.kind == "call")
  let callText := if calls.isEmpty then "" else
    s!"; at calls: {(calls.filter (·.decision == .inPlace)).length} transfers, {(calls.filter (·.decision != .inPlace)).length} copies"
  let entries := (sites.filter (·.kind == "loopEntry")).length
  let entryText := if entries == 0 then "" else s!"; {entries} copies at the entries of loops"
  let consumed := (out.map fun (_, _, sm) => sm.consumed.length).foldl (· + ·) 0
  let consText := if consumed == 0 then "" else s!"; {consumed} parameters consumed"
  let fns := (out.filter fun (_, ss, _) => ss.any fun s => kinds.contains s.kind && s.decision == .inPlace).length
  pure s!"{label}: {inPlace.length}/{stores.length} stores in place in {fns} functions ({", ".intercalate byKind}; in loops {(loopStores.filter (·.decision == .inPlace)).length}/{loopStores.length}); copies: {reasonText}{callText}{entryText}{consText}"

/-- The decisions of each instance (for the program's text) -/
def details (out : List (String × Array Site × Summ)) : List String :=
  out.filterMap fun (n, ss, sm) =>
    if ss.isEmpty then none
    else
      let ds := ss.toList.map fun s =>
        let k := if s.callee.isEmpty then s.kind else s!"{s.kind}({s.callee})"
        match s.decision with
        | .inPlace => s!"{k}:in-place"
        | .copy why => s!"{k}:copy({why})"
      some s!"{n}: {" ".intercalate ds}{if sm.consumed.isEmpty then "" else s!" consumes {sm.consumed}"}"

/-- The report of the analysis on the instances of a compiled crate: a summary in each of
the three configurations, and the decisions of each instance in the last one -/
def report (fns : List (AnyDeep N F G)) (insts : List (String × String × List (Ty N) × List CArg)) :
    List String × List String :=
  let is := instances fns insts
  let e := analyzeAll { params := true, calls := true, loops := true } is
  ([summary "within functions, the rules of the compiler (L.5c)" (analyzeAll { strict := true } is),
    summary "within functions (L.5c)" (analyzeAll {} is),
    summary "with consumed parameters and calls (L.5d)" (analyzeAll { params := true, calls := true } is),
    summary "with loop states (L.5e)" e], details e)

end

end Aeneas.Deep.CompileLOwn
