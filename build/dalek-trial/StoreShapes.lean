import Aeneas.Deep.CDriver
import Curve25519Dalek.Deep

namespace StoreShapes
open Lean Meta Elab Command Aeneas.Deep Aeneas.Deep.CPrint Aeneas.Deep.IR

section
variable {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] {σ : TyEnv}

partial def shapeE {Γ : List (Ty N)} {τ : Ty N} : IExpr N F G σ Γ τ → String
  | .var _ => "var"
  | .proj _ _ (elim := _) (inst := _) _ _ _ _ e => "proj(" ++ shapeE e ++ ")"
  | _ => "other"

def flatTy (resolve : Ty N → Ty N) (t : Ty N) : Bool := (resolve t).flatB

mutual
  partial def walkE {Γ : List (Ty N)} {τ : Ty N} (r : Ty N → Ty N) (inLoop : Bool) : IExpr N F G σ Γ τ → List String
    | .appVar _ a => ["setter" ++ (if inLoop then "@loop" else "")] ++ walkE r inLoop a
    | .call (.prim p) _ _ _ _ _ _ args => (match p, args with
        | .arrayUpdate, .cons (τ := t) c _ => [s!"arrayUpdate {shapeE c} {match r t with | .array e _ => if e.flatB then "flat" else "nested" | _ => "?"}" ++ (if inLoop then "@loop" else "")]
        | .sliceUpdate, .cons c _ => ["sliceUpdate " ++ shapeE c ++ (if inLoop then "@loop" else "")]
        | _, _ => []) ++ walkEs r inLoop args
    | .call _ _ _ _ _ _ _ args => walkEs r inLoop args
    | .tuple es => walkEs r inLoop es
    | .ctor _ _ (elim := _) (inst := _) _ _ _ _ args => walkEs r inLoop args
    | .proj _ _ (elim := _) (inst := _) _ _ _ _ e => walkE r inLoop e
    | .ite _ t e => walkE r inLoop t ++ walkE r inLoop e
    | .continue_ _ _ e | .break_ _ _ e => walkE r inLoop e
    | _ => []
  partial def walkEs {Γ : List (Ty N)} {tys : List (Ty N)} (r : Ty N → Ty N) (inLoop : Bool) : IExprs N F G σ Γ tys → List String
    | .nil => []
    | .cons e es => walkE r inLoop e ++ walkEs r inLoop es
  partial def walkS {Γ : List (Ty N)} {τ : Ty N} (r : Ty N → Ty N) (inLoop : Bool) : Stmt N F G σ Γ τ → List String
    | .pure e | .ret e => walkE r inLoop e
    | .letVal e _ k => walkE r inLoop e ++ walkS r inLoop k
    | .letStmt s _ k | .bindStmt s _ k => walkS r inLoop s ++ walkS r inLoop k
    | .call (.prim p) _ _ _ _ _ _ args => (match p, args with
        | .arrayUpdate, .cons (τ := t) c _ => [s!"arrayUpdate {shapeE c} {match r t with | .array e _ => if e.flatB then "flat" else "nested" | _ => "?"}" ++ (if inLoop then "@loop" else "")]
        | .sliceUpdate, .cons c _ => ["sliceUpdate " ++ shapeE c ++ (if inLoop then "@loop" else "")]
        | _, _ => []) ++ walkEs r inLoop args
    | .call _ _ _ _ _ _ _ args => walkEs r inLoop args
    | .ite _ t e => walkS r inLoop t ++ walkS r inLoop e
    | .switch _ (inst := _) _ _ _ _ scrut brs => walkE r inLoop scrut ++ walkB r inLoop brs
    | .loop _ init body => walkE r inLoop init ++ walkS r true body
    | .borrow _ _ _ _ _ _ args _ k => walkEs r inLoop args ++ walkS r inLoop k
    | _ => []
  partial def walkB {Γ : List (Ty N)} {shape : List (List (Ty N))} {τ : Ty N} (r : Ty N → Ty N) (inLoop : Bool) :
      SBranches N F G σ Γ shape τ → List String
    | .nil => []
    | .cons b bs => walkS r inLoop b ++ walkB r inLoop bs
end
end

def run {N F G : Type} [TypeNames N] [FunNames F N] [GlobalNames G N] [Repr N] [Repr F] [Repr G]
    [DecidableEq N] (fns : List (AnyDeep N F G)) : String := Id.run do
  let o := CompileL.compileCrate fns
  let is := CompileLOwn.instances fns o.insts
  let mut counts : List (String × Nat) := []
  for i in is do
    let inLoop := (i.name.splitOn "_loop").length > 1
    for k in walkS i.resolve inLoop i.s do
      counts := match counts.lookup k with
        | some n => (counts.filter (·.1 != k)) ++ [(k, n + 1)]
        | none => counts ++ [(k, 1)]
  pure ("\n".intercalate (counts.map fun (k, n) => s!"{n} {k}"))

syntax (name := shapesCmd) "#store_shapes" str ident : command

elab_rules : command
  | `(#store_shapes $path:str $crate:ident) => do
    let terms ← liftTermElabM (crateDeepTerms (some crate.getId))
    let txt ← liftTermElabM do
      let pk ← packageDeepTerms terms
      let app := mkAppN (Lean.mkConst ``StoreShapes.run)
        #[pk.N, pk.F, pk.G, pk.instN, pk.dF, pk.dG, pk.reprN, pk.reprF, pk.reprG, pk.decEqN, pk.fns]
      unsafe evalExpr' String ``String app (safety := .unsafe)
    IO.FS.writeFile path.getString txt
    logInfo m!"written"

end StoreShapes

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#store_shapes "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/storeshapes.txt" Curve25519Dalek
