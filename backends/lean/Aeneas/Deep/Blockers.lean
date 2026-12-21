module
public import Aeneas.Deep.Compile
@[expose] public section

/-! # Every blocker of a deep term

`Compile.compile` stops at the first node it does not compile. For the measure of the coverage
(`#deep_report`, the closure of the outputs: `Closure.lean`), `Compile.blockers` lists them
all: it follows the compiler node by node, in its order, and goes on where the compiler
throws. So that:

- `compile e` succeeds exactly when `blockers e` is empty;
- when `compile e` fails with something else than `closureVar`, that is the first blocker
  which is not `closureVar`.

Neither is proved: `#deep_report check` compares the two on every term of the environment.
The discipline of the closures (`Stmt.borrowsOk`, which the compiler runs on the body it
compiled) is followed on the deep term, with the same marks, so that its failures are listed
next to the others (the compiler only finds them on a body which compiles).

`Compile.refs` lists the functions and the globals of the crate a term refers to, with their
arguments: the edges of the call graph, for a body which does not compile too. Not verified,
and no part of the compiler. -/

namespace Aeneas.Deep

/-- The leaf of a cause, as `#deep_report` writes it -/
def Leaf.cause : Leaf → String
  | .lit => "lit"
  | .fn s => s!"fn {s}"
  | .global s => s!"global {s}"
  | .ctor s => s!"ctor {s}"
  | .proj s => s!"proj {s}"
  | .binop s => s!"binop {s}"
  | .unop s => s!"unop {s}"
  | .other s => s!"other {s}"

namespace Compile

open Aeneas.Std Aeneas.Deep.IR

/-- A blocker as a cause: one line, the same text for the terms the drivers evaluate and for
those `#deep_report` reduces -/
def Unsupported.cause : Unsupported → String
  | .leaf t => s!"leaf {t.cause}"
  | .lambda => "lambda"
  | .application => "application"
  | .shallow => "shallow"
  | .loopBody => "loopBody"
  | .effectInExpr => "effectInExpr"
  | .fallibleInExpr => "fallibleInExpr"
  | .closureVar => "closureVar"

variable {N F G : Type} [TypeNames N] [FunSigs F N] [GlobalNames G N] {σ : TyEnv}

/-- Is this term the call of an `index_mut` primitive, which `compileStmt` binds with a
`borrow`? -/
def bindsBorrow {Γ : List (Ty N)} {τ : Ty N} : Expr N F G σ Γ τ → Bool
  | .call f _ _ _ _ _ _ _ => f.isIndexMut
  | _ => false

/-- An effect where the compiler expects a pure expression -/
def effIn (stmt : Bool) : List Unsupported := if stmt then [] else [.effectInExpr]

mutual
  /-- The blockers of a term, in the order the compiler meets them. `stmt`: the term is in the
  position of a statement (`compileStmt`), not of a pure expression (`compileExpr`); `bs`: the
  marks of `Stmt.borrowsOk` (the variables bound to the backward function of a borrow). -/
  def blockersE {Γ : List (Ty N)} {τ : Ty N} (stmt : Bool) (bs : List Bool) :
      Expr N F G σ Γ τ → List Unsupported
    | .var v => if bs.getD v.toNat false then [.closureVar] else []
    | .uscalarLit _ _ _ => []
    | .iscalarLit _ _ _ => []
    | .boolLit _ => []
    | .unitLit => []
    | .scalarBitop _ _ a b => blockersE false bs a ++ blockersE false bs b
    | .bitNot _ a => blockersE false bs a
    | .cast _ _ a => blockersE false bs a
    | .castFromBool _ a => blockersE false bs a
    | .boolBinop _ a b => blockersE false bs a ++ blockersE false bs b
    | .boolNot a => blockersE false bs a
    | .bne (inst := _) a b => blockersE false bs a ++ blockersE false bs b
    | .decide c => blockersC bs c
    | .ite c t e => blockersC bs c ++ blockersE stmt bs t ++ blockersE stmt bs e
    | .matchVal a _ _ t e => blockersE false bs a ++ blockersE stmt bs t ++ blockersE stmt bs e
    | .tuple es => blockersEs bs es
    | .array _ _ _ es => blockersEs bs es
    | @Expr.ctor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ args => blockersEs bs args
    | @Expr.proj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e => blockersE false bs e
    | .global _ _ _ τ _ => if !stmt && τ.isResult then [.fallibleInExpr] else []
    | .call f _ _ _ output _ _ args =>
      (if output.isResult then
        (if stmt then (if f.isIndexMut then [.closureVar] else []) else [.fallibleInExpr])
       else []) ++ blockersEs bs args
    | .continue_ _ _ e => blockersE false bs e
    | .break_ _ _ e => blockersE false bs e
    | .leaf tag _ _ => [.leaf tag]
    | .app f a =>
      match f with
      -- the application of a variable: the backward function of a borrow
      | .var v => (if bs.getD v.toNat false then [] else [.closureVar]) ++ blockersE false bs a
      | f =>
        -- the head of the application when it is a leaf, as the compiler reports it
        (match blockersE false bs f with
         | [] => [.application]
         | l => l) ++ blockersE false bs a
    | .lam _ _ _ => [.lambda]
    | .shallow _ _ => [.shallow]
    | .let_ (α := α) (Δ := Δ) e _ k =>
      effIn stmt ++ blockersE true (List.replicate Δ.length false ++ bs) k ++
        (if α.isResult then
          (match compileExpr e with
           | .ok _ => []
           | .error _ => [.effectInExpr]) ++ blockersE false bs e
         else blockersE true bs e)
    | .bind (Δ := Δ) e p k =>
      effIn stmt ++
      -- the borrow idiom: the bind of an `index_mut` primitive is a `borrow` (the blockers of
      -- the call, as a statement, are `closureVar` then those of its arguments)
      (if bindsBorrow e then
        (blockersE true bs e).drop 1 ++ blockersE true (p.borrowMarks ++ bs) k
       else blockersE true bs e ++ blockersE true (List.replicate Δ.length false ++ bs) k)
    | .scalarBinop _ _ a b => effIn stmt ++ blockersE false bs a ++ blockersE false bs b
    | .neg _ a => effIn stmt ++ blockersE false bs a
    | .assert c => effIn stmt ++ blockersC bs c
    | .ok (τ := τ) e =>
      effIn stmt ++
        (if τ.isResult then
          (match compileExpr e with
           | .ok _ => []
           | .error _ => [.effectInExpr]) ++ blockersE false bs e
         else blockersE true bs e)
    | .fail _ _ => effIn stmt
    | @Expr.match_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s brs =>
      effIn stmt ++ blockersE false bs s ++ blockersBr bs brs
    | .loop (.lam (Δ := Δ) _ _ b) init =>
      effIn stmt ++ blockersE false bs init ++
        blockersE true (List.replicate Δ.length false ++ bs) b
    | .loop _ init => effIn stmt ++ .loopBody :: blockersE false bs init
  termination_by structural e => e

  def blockersEs {Γ : List (Ty N)} {tys : List (Ty N)} (bs : List Bool) :
      Exprs N F G σ Γ tys → List Unsupported
    | .nil => []
    | .cons e es => blockersE false bs e ++ blockersEs bs es
  termination_by structural es => es

  def blockersC {Γ : List (Ty N)} (bs : List Bool) : Cond N F G σ Γ → List Unsupported
    | .bool b => blockersE false bs b
    | .not c => blockersC bs c
    | .eq (inst := _) a b => blockersE false bs a ++ blockersE false bs b
    | .lt (ord := _) (inst := _) a b => blockersE false bs a ++ blockersE false bs b
    | .le (ord := _) (inst := _) a b => blockersE false bs a ++ blockersE false bs b
    | .gt (ord := _) (inst := _) a b => blockersE false bs a ++ blockersE false bs b
    | .ge (ord := _) (inst := _) a b => blockersE false bs a ++ blockersE false bs b
  termination_by structural c => c

  def blockersBr {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} (bs : List Bool) :
      Branches N F G σ Γ shape τ → List Unsupported
    | .nil => []
    | .cons (Δ := Δ) b brs =>
      blockersE true (List.replicate Δ.length false ++ bs) b ++ blockersBr bs brs
  termination_by structural brs => brs
end

/-- Every node of the body of a function which `compile` does not compile, in its order -/
def blockers {Γ : List (Ty N)} {τ : Ty N} (e : Expr N F G σ Γ τ) : List Unsupported :=
  blockersE true [] e

/-- A reference of a term to the closed world of the crate: a function or a global, at its
type and const-generic arguments (descriptors over the parameters of the term) -/
inductive Ref (N F G : Type) where
  | fn (f : F) (targs : List (Ty N)) (cargs : List CArg)
  | global (g : G) (targs : List (Ty N)) (cargs : List CArg)

mutual
  /-- The functions and the globals of the crate a term refers to (under the lambdas too) -/
  def refsE {Γ : List (Ty N)} {τ : Ty N} : Expr N F G σ Γ τ → List (Ref N F G)
    | .var _ => []
    | .leaf _ _ _ => []
    | .app f a => refsE f ++ refsE a
    | .lam _ _ b => refsE b
    | .let_ e _ k => refsE e ++ refsE k
    | .bind e _ k => refsE e ++ refsE k
    | .ite c t e => refsC c ++ refsE t ++ refsE e
    | .matchVal a _ _ t e => refsE a ++ refsE t ++ refsE e
    | .scalarBinop _ _ a b => refsE a ++ refsE b
    | .scalarBitop _ _ a b => refsE a ++ refsE b
    | .neg _ a => refsE a
    | .bitNot _ a => refsE a
    | .cast _ _ a => refsE a
    | .castFromBool _ a => refsE a
    | .boolBinop _ a b => refsE a ++ refsE b
    | .boolNot a => refsE a
    | .bne (inst := _) a b => refsE a ++ refsE b
    | .uscalarLit _ _ _ => []
    | .iscalarLit _ _ _ => []
    | .boolLit _ => []
    | .unitLit => []
    | .decide c => refsC c
    | .assert c => refsC c
    | .ok e => refsE e
    | .fail _ _ => []
    | .tuple es => refsEs es
    | .array _ _ _ es => refsEs es
    | @Expr.ctor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ args => refsEs args
    | @Expr.proj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e => refsE e
    | @Expr.match_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s brs => refsE s ++ refsBr brs
    | .call f targs cargs _ _ _ _ args =>
      (match f with
       | .crate g => [.fn g targs cargs]
       | .prim _ => []) ++ refsEs args
    | .global g targs cargs _ _ => [.global g targs cargs]
    | .continue_ _ _ e => refsE e
    | .break_ _ _ e => refsE e
    | .loop body init => refsE body ++ refsE init
    | .shallow _ _ => []
  termination_by structural e => e

  def refsEs {Γ : List (Ty N)} {tys : List (Ty N)} : Exprs N F G σ Γ tys → List (Ref N F G)
    | .nil => []
    | .cons e es => refsE e ++ refsEs es
  termination_by structural es => es

  def refsC {Γ : List (Ty N)} : Cond N F G σ Γ → List (Ref N F G)
    | .bool b => refsE b
    | .not c => refsC c
    | .eq (inst := _) a b => refsE a ++ refsE b
    | .lt (ord := _) (inst := _) a b => refsE a ++ refsE b
    | .le (ord := _) (inst := _) a b => refsE a ++ refsE b
    | .gt (ord := _) (inst := _) a b => refsE a ++ refsE b
    | .ge (ord := _) (inst := _) a b => refsE a ++ refsE b
  termination_by structural c => c

  def refsBr {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} :
      Branches N F G σ Γ shape τ → List (Ref N F G)
    | .nil => []
    | .cons b brs => refsE b ++ refsBr brs
  termination_by structural brs => brs
end

/-- The functions and the globals of the crate the body of a function refers to -/
def refs {Γ : List (Ty N)} {τ : Ty N} (e : Expr N F G σ Γ τ) : List (Ref N F G) := refsE e

end Compile

namespace Closure

/-- An instance of the graph of an output, for the measure of its closure (`Closure.lean`):
what the back ends report of each instance they reach -/
structure Node where
  name : String
  /-- Why the instance is not in the output (empty when it is) -/
  refusal : String := ""
  /-- Every cause of the refusal -/
  causes : List String := []
  /-- The instances its deep term refers to (functions and globals) -/
  callees : List String := []
  /-- In the file. An instance which only refused functions reach is checked for the
  measure, and is not printed. -/
  emitted : Bool := true
  deriving Repr, Inhabited

end Closure

end Aeneas.Deep
