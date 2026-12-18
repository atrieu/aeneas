module
public import Std.Data.HashMap
public import Aeneas.Deep.Blockers
@[expose] public section

/-! # The closure of an output

The measure of the coverage of a crate (`PLAN-compiler.md`, "Dalek coverage: the plan"). An
instance in the output of a back end (the C file, the L program) is usable when every
instance it refers to, transitively, is in the output: it is *closed*. The count of the
instances in the output says little of that: one function which is refused keeps open
everything which calls it.

The back ends give the graph (`Node`, in `Blockers.lean`: an instance, why it is not in the
output, with every cause, and the instances its deep term refers to; the drivers `#deep_c` and `#deep_l` write
it to a file with `closure := "file"`), and `analyse` reads the measure off it, for a set of
roots: the instances reachable, those in the output, those which are closed; the roots which
are closed and what keeps the others open; for each cause the instances it keeps open and
those it alone keeps open; the missing instances by the number of their dependents. With
`groups` (the stages of a plan: a label and the texts which a cause of the stage contains),
the same by group, and the instances which are closed once the groups up to each are done.

That count is exact for what the graph holds: every blocker of a body which does not compile
(`Compile.blockers`), and its references. It is an upper bound for what it does not: a body
which compiles once its blockers are gone may still be refused by a back end, and a call
which is a leaf today (a function outside the closed world) hides what it will call.

Not verified: an analysis of the outputs. -/

namespace Aeneas.Deep.Closure

/-- `sub` occurs in `s` -/
def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def sanitize (s : String) : String :=
  s.map fun c => if c == '\t' || c == '\n' || c == '\r' then ' ' else if c == '|' then '/' else c

/-- The line of a node in the file of a graph: its name, whether it is in the file, the
refusal, the causes (separated by ` | `) and the callees (by `,`), separated by tabs -/
def Node.line (n : Node) : String :=
  "\t".intercalate [sanitize n.name, if n.emitted then "1" else "0", sanitize n.refusal,
    " | ".intercalate (n.causes.map sanitize), ",".intercalate n.callees]

def serialize (nodes : Array Node) : String :=
  "\n".intercalate (nodes.map (·.line)).toList ++ "\n"

def parse (text : String) : Array Node :=
  (text.splitOn "\n").toArray.filterMap fun l =>
    match l.splitOn "\t" with
    | [name, em, refusal, causes, callees] =>
      some { name, emitted := em == "1", refusal,
             causes := if causes.isEmpty then [] else causes.splitOn " | ",
             callees := if callees.isEmpty then [] else callees.splitOn "," }
    | _ => none

/-- What to measure -/
structure Options where
  /-- The instances to measure from (all of them when empty) -/
  roots : List String := []
  /-- The instances whose name contains one of these are left out of the graph (the other
  configurations of a crate translated for several targets) -/
  skip : List String := []
  /-- The causes by group, in order: a label and the texts a cause of the group contains. A
  cause is of the first group which has it; the others are of the first group without texts
  (the residue, at its place in the order), of a last group `other` if there is none. -/
  groups : List (String × List String) := []
  /-- The lines of the tables without a fixed length -/
  top : Nat := 20

/-- The graph: the nodes kept, a node without a body for every callee which has none (its
cause names it, `no body: f`: a function outside the deep terms, with no model), and the
edges both ways -/
structure Graph where
  nodes : Array Node
  succ : Array (Array Nat)
  pred : Array (Array Nat)

def mkGraph (skip : List String) (nodes : Array Node) : Graph := Id.run do
  let skipped (n : String) : Bool := skip.any (has n ·)
  let mut arr : Array Node := #[]
  let mut idx : Std.HashMap String Nat := {}
  for n in nodes do
    if skipped n.name || idx.contains n.name then continue
    idx := idx.insert n.name arr.size
    arr := arr.push n
  for i in [0:arr.size] do
    for c in arr[i]!.callees do
      if skipped c || idx.contains c then continue
      idx := idx.insert c arr.size
      arr := arr.push { name := c, refusal := "no body", causes := [s!"no body: {c}"],
                        emitted := false }
  let mut succ : Array (Array Nat) := Array.replicate arr.size #[]
  let mut pred : Array (Array Nat) := Array.replicate arr.size #[]
  for i in [0:arr.size] do
    for c in arr[i]!.callees do
      if let some j := idx[c]? then
        unless succ[i]!.contains j do
          succ := succ.modify i (·.push j)
          pred := pred.modify j (·.push i)
  pure ⟨arr, succ, pred⟩

/-- The nodes reachable from `starts` along `adj`, among those `allowed` -/
def reach (adj : Array (Array Nat)) (starts : List Nat) (allowed : Nat → Bool) : Array Bool :=
  Id.run do
    let mut seen : Array Bool := Array.replicate adj.size false
    let mut stack : List Nat := starts
    while !stack.isEmpty do
      let i := stack.head!
      stack := stack.tail
      if seen[i]! || !allowed i then continue
      seen := seen.set! i true
      stack := adj[i]!.toList ++ stack
    pure seen

/-- The union of two sorted lists without duplicates -/
def union : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: union xs (y :: ys)
    else if y < x then y :: union (x :: xs) ys
    else x :: union xs ys

def subset (xs ys : List Nat) : Bool := xs.all ys.contains

def pad (n : Nat) (w : Nat := 6) : String :=
  let s := toString n
  "".pushn ' ' (w - s.length) ++ s

/-- The measure of a graph: the first line, and the whole report -/
structure Analysis where
  headline : String
  text : String

def analyse (o : Options) (nodes : Array Node) : Analysis := Id.run do
  let g := mkGraph o.skip nodes
  let n := g.nodes.size
  let idx : Std.HashMap String Nat :=
    (List.range n).foldl (fun m i => m.insert g.nodes[i]!.name i) {}
  -- the roots
  let unknown := o.roots.filter fun r => !idx.contains r
  let roots : List Nat := if o.roots.isEmpty then List.range n else o.roots.filterMap (idx[·]?)
  let live := reach g.succ roots fun _ => true
  let ok (i : Nat) : Bool := g.nodes[i]!.refusal.isEmpty
  -- the labels: the groups, or the causes themselves
  let grouped := !o.groups.isEmpty
  let mut labels : Array String := (o.groups.map (·.1)).toArray
  let mut labelIdx : Std.HashMap String Nat := {}
  let mut own : Array (List Nat) := Array.replicate n []
  for i in [0:n] do
    if !live[i]! || ok i then continue
    let causes := if g.nodes[i]!.causes.isEmpty then [g.nodes[i]!.refusal] else g.nodes[i]!.causes
    let mut set : List Nat := []
    for c in causes do
      let mut l := labels.size
      if grouped then
        match o.groups.findIdx? (fun (_, subs) => subs.any (has c ·)) with
        | some k => l := k
        | none =>
          match o.groups.findIdx? (fun (_, subs) => subs.isEmpty) with
          | some k => l := k
          | none =>
            match labels.findIdx? (· == "other") with
            | some k => l := k
            | none => labels := labels.push "other"
      else
        match labelIdx[c]? with
        | some k => l := k
        | none =>
          labelIdx := labelIdx.insert c labels.size
          labels := labels.push c
      set := union set [l]
    own := own.set! i set
  -- for every instance, the labels of the missing instances it reaches; for a missing
  -- instance, the instances of the output which reach it
  let mut sets : Array (List Nat) := Array.replicate n []
  let mut dependents : Array Nat := Array.replicate n 0
  for m in [0:n] do
    if !live[m]! || ok m then continue
    let up := reach g.pred [m] fun i => live[i]!
    for i in [0:n] do
      if up[i]! then
        sets := sets.modify i (union · own[m]!)
        if ok i then dependents := dependents.modify m (· + 1)
  let lives := (List.range n).filter fun i => live[i]!
  let total := lives.length
  let okCount := (lives.filter ok).length
  let closed := (lives.filter fun i => sets[i]!.isEmpty).length
  let hidden := (lives.filter fun i => ok i && !g.nodes[i]!.emitted).length
  let pct (k : Nat) : String := if total == 0 then "" else s!" ({100 * k / total}%)"
  let headline := s!"closure: {closed} of {total} instances closed{pct closed}; {okCount} compiled" ++
    (if hidden == 0 then "" else s!" ({hidden} of them reached through refused functions only: not in the file)") ++
    s!", {total - okCount} missing"
  let mut out : Array String := #[headline]
  if !o.skip.isEmpty then out := out.push s!"left out: the instances whose name contains {o.skip}"
  -- the roots
  if !o.roots.isEmpty then
    out := out.push s!"roots ({o.roots.length}): the instances the root reaches, those which are missing, and what keeps it open"
    for r in o.roots do
      match idx[r]? with
      | none => out := out.push s!"  unknown  {r}"
      | some i =>
        let below := reach g.succ [i] fun _ => true
        let rs := (List.range n).filter fun j => below[j]!
        let miss := (rs.filter fun j => !ok j).length
        let why := ", ".intercalate (sets[i]!.map fun l => labels[l]!)
        out := out.push <|
          (if sets[i]!.isEmpty then "  closed " else "  open   ") ++
          s!"{pad rs.length 5} {pad miss 4}  {r}" ++ (if sets[i]!.isEmpty then "" else s!"  <- {why}")
    if !unknown.isEmpty then out := out.push s!"  ({unknown.length} roots are not instances of the graph)"
  -- the causes
  let rows : List (Nat × Nat × Nat × Nat) := (List.range labels.size).map fun l =>
    let missing := (lives.filter fun i => !ok i && own[i]!.contains l).length
    let kept := (lives.filter fun i => ok i && sets[i]!.contains l).length
    let sole := (lives.filter fun i => ok i && sets[i]! == [l]).length
    (l, missing, kept, sole)
  if grouped then
    out := out.push "groups: the missing instances of the group, the instances of the output it keeps open, those it alone keeps open, and the instances closed once the groups up to it are done"
    out := out.push s!"  {"".pushn ' ' 28}  {pad closed}{pct closed}  today"
    for (l, missing, kept, sole) in rows do
      let upTo := List.range (l + 1)
      let after := (lives.filter fun i => subset sets[i]! upTo).length
      out := out.push s!"  {pad missing} {pad kept 10} {pad sole 10}  {pad after}{pct after}  {labels[l]!}"
  else
    out := out.push "causes: the missing instances with the cause, the instances of the output it keeps open, those it alone keeps open"
    let sorted := rows.toArray.qsort fun a b => a.2.2.1 > b.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.1 > b.2.1)
    for (l, missing, kept, sole) in sorted.toList.take o.top do
      out := out.push s!"  {pad missing} {pad kept 10} {pad sole 10}  {labels[l]!}"
    if sorted.size > o.top then out := out.push s!"  … ({sorted.size - o.top} more)"
  -- the cut
  let cut := ((lives.filter fun i => !ok i).toArray.qsort fun a b =>
    dependents[a]! > dependents[b]! || (dependents[a]! == dependents[b]! && g.nodes[a]!.name < g.nodes[b]!.name))
  out := out.push "the cut: the missing instances by the instances of the output which depend on them"
  for i in cut.toList.take o.top do
    let nd := g.nodes[i]!
    let why := if nd.causes.isEmpty then nd.refusal else "; ".intercalate nd.causes
    out := out.push s!"  {pad dependents[i]!}  {nd.name}  [{why}]"
  if cut.size > o.top then out := out.push s!"  … ({cut.size - o.top} more)"
  pure { headline, text := "\n".intercalate out.toList }

end Aeneas.Deep.Closure
