# Plan: a verified compiler from the deep representation to a small imperative language

Goal: a compiler, written and verified in Lean, from the deep terms produced by `-deep`
(`Aeneas.Deep.Expr`, see `PLAN.md` and `documentation/deep-embedding.md`) to a small
C-shaped imperative IR, with a proof that the compiled program behaves like the deep
term's denotation, hence (by the `f.deep_eq` theorems) like the translated Rust function.
C itself is produced from the IR by a small *trusted* printer, as in Fiat-Crypto: the
verified pipeline stops at the IR, and the printer is kept small enough to review and is
checked by differential testing.

## 0. What the deep representation gives and lacks

The deep AST has first-order *control structure* (binds, lets, ifs, matches, loops) but
*shallow leaves*: a call `incr x` is `(.leaf (.fn "demo::incr") (fun x => incr x))`, an
addition is `(.leaf (.binop "panic.+::<u32>") (fun x y => x + y))`. The leaf's string tag
is metadata; the leaf's meaning is an opaque Lean function. This was the right choice for
the `rfl` theorems, but a compiler cannot compile a Lean function: it needs to know *which*
function or primitive a leaf is, as data. The first phase of this project is therefore a
**first-order leaf layer**, and it is the only part that touches Aeneas itself.

Data from the trial on curve25519-dalek (1,912 deep terms):

| | count |
|---|---|
| monadic binds / pure lets | 7,919 / 477 |
| calls (leaves tagged `.fn`) | 8,101 |
| constructors / projections / binops / unops / globals | 1,559 / 979 / 1,385 / 419 / 292 |
| matches / ifs / asserts / loops | 348 / 144 / 85 / 291 |
| lambdas outside loop bodies (closures) | 6 definitions |
| applications of a variable (calls to backward functions returned by callees) | 194 |

Nearly everything is first-order straight-line code with calls, matches and loops. The
two higher-order features come from Aeneas's treatment of mutable borrows: a function
returning `&mut` yields a backward closure (6 definitions here), and library functions
such as `index_mut` return one that the caller applies later (194 sites). A small
imperative language has no closures, so these need a dedicated treatment (section 3).

## 1. Phase A: first-order leaves (Aeneas side)

Replace the string-tagged leaves by structured, generated data, keeping the shallow value
next to it so that the `rfl` theorems keep working:

- **Primitives.** Dedicated nodes with a *fixed* denotation defined in the library:
  `scalarBinop (op : ScalarBinOp) (ty)`, `scalarUnop`, `cast`, comparisons (already
  `Cond`), `ok`, `fail`, `assert`, tuples, `decide`. For each, the library defines
  `op.denote` by cases (`| .add, ty => HAdd.hAdd`), reducible, so that the shallow printer's
  `x + y` and the deep node denote the same term definitionally. The printer stops
  eta-expanding these leaves.
- **Closed world of the crate.** Per crate, generate an inductive `FunName` (one
  constructor per translated function, with its signature as data `sig : FunName → Sig`),
  an implementation table `impl : (f : FunName) → f.sig.denote` (the shallow functions),
  a deep table `deepImpl : (f : FunName) → Expr f.sig.inputs f.sig.output`, and the
  assembled theorem `∀ f, impl f = fun args => (deepImpl f).denote args` (from the
  per-function `deep_eq`). Calls become `Expr.call (f : FunName) (args)`, denoting
  `impl f`. Likewise a `TypeName` inductive with variant/field descriptors, and
  constructor / projection / match nodes indexed by it; the generated eliminators gain the
  *lawful* decomposition `cases : T → Σ i, HList (fields i)` with the law
  `elim x alts = uncurry (alts i) (cases x)`, proved by `cases x; rfl`, so that a compiler
  and its proof can inspect scrutinees.
- **Library primitives.** Calls to the standard-library models (`Array.index_usize`,
  `Vec.push`, `core.num.U32.wrapping_add`, …) become `Expr.prim (p : PrimName) (args)`
  with a fixed denotation table in the library; the target language reuses this table for
  its own primitive instructions, so their correctness is by reflexivity. A `PrimName`
  enumeration is maintained by hand (or extracted from the `rust_fun` attributes), and it
  only contains operations the C printer can express (with an explicit check for the
  fallible ones).
- **Trait implementations.** Trait impls are records of functions; a method call through
  a dictionary parameter is a projection followed by a call. Generate an `ImplName` table
  (impl → method → `FunName`) so that, once generics are instantiated, such calls resolve
  to direct calls at compile time.

Everything else (generics as binders, `HList` environments, `rfl` theorems) is unchanged.
After this phase a deep term is a closed first-order program over named functions and
primitives, which is what a compiler consumes.

## 2. Phase B: the C-shaped IR and its semantics

A WHILE-style language shaped like C, whose *values are Lean values* of the shallow types
(a typed store), and whose semantics is a definitional interpreter into the same `Result`
monad as the translation:

```
e ::= x | lit | prim p (e₁ … eₙ) | ctor T v (e₁ … eₙ) | proj T f e            -- pure, C-expressible
s ::= x := e | x ← call f (e₁ … eₙ) | x ← prim p (…) (fallible primitives: checked arithmetic, …)
    | s₁ ; s₂ | if c then s₁ else s₂ | switch e { v ⟨x₁ … xₖ⟩ ⇒ s } | assert c
    | loop s | continue | break | return e | fail err
```

`exec : Stmt → Store → Result (Store ⊕ Value)` is defined by structural recursion plus
`partial_fixpoint` for `loop`, exactly like `Std.loop`. Choosing the same monad is what
makes the correctness statement an *equation* rather than a simulation diagram, following
the Interaction-Trees approach to compiler correctness (both semantics denote into the
same monad; correctness is equality/bisimulation of the two denotations).

Decisions fixed by the C target:

- **Typed store with Lean values.** The IR keeps Lean types (`U32`, generated ADTs,
  `Array α n`, `Vec α`, …); the printer maps them to C types. No untyped value domain and
  no encoding lemmas: since the printer is trusted anyway, the verified part gains nothing
  from a memory-level value representation, and the typed IR gives the printer the type
  information it needs.
- **Tuples are flattened** into one local per component in the IR, and a function
  returning a tuple returns through out-parameters. The store invariant of the proof
  relates an environment tuple to its component variables.
- **Monomorphic instances.** The compiler runs on deep terms instantiated at concrete
  types and dictionaries (`f.deep (T := U32) inst`), so the IR has no generics. A
  monomorphization pass computes the set of instances reachable from the entry points
  (the public Rust functions); each instance is compiled and proved separately, and
  dictionary method calls resolve to direct calls through the `ImplName` table.
- **Primitives are C-expressible.** Fallible scalar operations (overflow-checked
  arithmetic, shifts, casts, division) are fallible IR primitives whose failure the
  printer renders as a check plus error return; wrapping and bit operations are pure.
  Anything outside the `PrimName` table makes the function uncompilable, reported as such.
- **Value semantics.** Arrays and vectors are copied in the IR semantics. In-place updates
  are a printer concern (section 7).

## 3. Phase C: closures and mutable borrows

Options, in the order they should be tried:

1. **First-order fragment only.** Compile functions whose deep terms have no `lam` outside
   loop bodies and no application of a variable; report the rest. On dalek this covers all
   but the 6 definitions with closures and the 194 backward-function sites (which cluster
   in a limited number of functions).
2. **Borrow idioms.** The 194 sites follow a fixed shape produced by Aeneas:
   `let (x, back) ← index_mut v i; …; let v' := back x'`. The compiler recognizes the
   shape and lowers it to the imperative `x := v[i]; …; v[i] := x'`, with one lemma per
   library primitive relating the model of `index_mut` and its backward function to the
   in-place update (`back x' = Array.update v i x'`, provable from the models). This is
   the inverse of Aeneas's own transformation and recovers the imperative view of `&mut`.
3. **General closures by defunctionalization.** Each `lam` becomes a tagged environment
   record plus a generated `apply` function; the proof is a classic but sizeable
   simulation. Only if (1)+(2) leave something that matters. For the backward functions
   returned by *translated* functions (`choose`, `list_nth_mut`), the same idiom as (2)
   applies at the call sites, so (3) may never be needed.

## 4. Correctness statement and proof structure

For a translated function `f` with first-order deep term `d = deepImpl f`:

```
theorem compile_correct (f : FunName) (args : HList f.sig.inputs) :
  exec (compileFun f) (storeOf args) = Result.map (fun v => inr v) (impl f args)
```

(`impl f args = (deepImpl f).denote args` is the deep theorem; the right-hand side is the
denotation of the deep term.) The proof is by induction on the deep term with a store
invariant "the store agrees with the `HList` environment on the variables in scope":

- `var`, literals, primitives, constructors, projections: reflexivity, since the target
  primitives reuse the denotation tables.
- `bind` / `let`: `Std.bind` of the two sides, by the monad laws and the invariant on the
  extended store.
- `ite` / `assert` / `decide`: `ite` on the same decidable proposition on both sides.
- `match`: the lawful eliminator decomposes the scrutinee; `switch` does the same.
- `loop`: both sides are least fixpoints of monotone functionals in the same CCPO; the
  equation is proved by fixpoint induction (the `partial_fixpoint` induction principles
  and the `Lean.Order` library that `Aeneas.Std.WP` already uses). This is the one
  non-routine case.
- `call`: by the induction hypothesis on the callee's compiled body (the closed world
  gives a well-founded order: mutual recursion is handled by proving all functions of a
  recursive group together, or by proving the open statement "if the callees are correct
  then so is the caller" and closing it by fixpoint induction over the whole table).

Divergence and failure come for free from working in `Result`: equality of ITrees
covers `div` and `fail` without separate statements.

## 5. Phases and effort

| Phase | Content | Effort |
|---|---|---|
| A | first-order leaves: primitive nodes, `FunName`/`TypeName`/`ImplName` tables, lawful eliminators, `PrimName` table; printer and library changes; tests | 2 weeks |
| B | the IR, its interpreter, monomorphization, the compiler for the first-order fragment (straight-line, ifs, matches, calls, loops, flattened tuples) | 1 to 2 weeks |
| D | correctness proof for the first-order fragment, loops last | 2 to 3 weeks |
| C | borrow idioms (recognition, lowering, per-primitive lemmas), then measure what is left | 1 to 2 weeks |
| P | the trusted C printer and its differential tests (section 7) | 1 week |
| E | optional: defunctionalization for the remaining closures | open |

Phase A is also independently useful: it makes the deep terms closed first-order programs,
which the operational semantics discussed earlier and any other tool would want too.
Phase P can start as soon as phase B exists, before the proofs.

## 6. Risks

- **Scope creep in phase A.** The set of primitives in real code is large (the dalek
  translation references hundreds of library functions). Keep `PrimName` open-ended:
  unknown library calls stay shallow leaves and make the function uncompilable, reported
  as such, rather than blocking the whole crate.
- **Loop proof.** Fixpoint induction over two `partial_fixpoint` definitions in the ITree
  monad is the proof most likely to need library lemmas that do not exist yet.
- **Evaluation order and effects.** The deep terms are in monadic normal form, so effects
  are already sequenced; keep the target's pure expressions genuinely pure (no fallible
  primitive inside an expression) to avoid an order-of-evaluation argument.
- **Printer trust.** Everything the printer decides is unverified: type layouts, the
  `Result` calling convention, overflow checks, copying versus in-place updates. Keep each
  of these a small table or a local rule, and keep the differential tests running on every
  change.

## 7. Phase P: the trusted C printer

A small function from the IR to C text. Since P.4 it renders the *unchecked* semantics of
the IR, `Stmt.execU` (`Aeneas/Deep/Unchecked.lean`), clause for clause. Its contract: on
an environment where `s.execU env = some v`, the C function returns `v`. The checks of the
model are not rendered: `execU` is `none` where the model fails (an overflow of the
checked arithmetic wraps, an access out of bounds, an assertion and a failure are
undefined), and the C computes anything there. Two verified theorems carry the contract
back to the model: `Stmt.execU_of_exec` (a run of `exec` which is `ok v` is a run of
`execU` which is `some v`) and `Compile.compile_execU` (with `compile_correct`: a run of
the deep term, hence of the Rust model, which returns `v` is a run of the IR whose
unchecked execution returns `v`). The specifications users prove about the model are of
the shape "under the precondition, the model returns `v` and `v` satisfies the
specification", so under the precondition the C returns that `v`. A panic of the Rust
source is therefore a bug the proof excludes, never a way to validate an input: an input
validation returns a value (`Option`, `Result`), which compiles as an ordinary ADT.

What it decides, and therefore what is trusted:

- **Types.** Scalars to `uint*_t`/`int*_t`/`size_t`, `Bool` to `bool`, generated ADTs to
  tagged unions (structs with a tag and a union of field structs), flattened tuples to
  separate variables or a struct, `Array α n` to a fixed C array inside a struct, `Vec α`
  and slices to a length plus a heap buffer. One C program per Aeneas target configuration
  (`x86_64` / `i686`), since `usize` and the translation itself differ.
- **Calling convention.** A function returns its value (`Ty.value` of its type): a
  `Result τ` function returns a `τ`, a `Result Unit` function a `unit_t`. Globals are
  nullary functions.
- **Primitives.** A table from `PrimName` to C, one rule per clause of `execU`: the
  checked `+ - *` are computed in the unsigned type of the width and converted back (they
  wrap, as `ScalarBinop.denoteU` says, and no signed overflow occurs in the C); `/ % << >>`,
  the negation and the casts are C's (undefined exactly where the model fails); the
  accesses read and write with no bounds check; `assert` is not rendered; `fail` is
  `abort()`.
- **Memory.** Value semantics by default: assignments of arrays and structs copy. The
  borrow-idiom lowering of phase C emits an explicit in-place update instruction whose IR
  semantics is still the functional update; the printer renders it in place, which is
  sound when the old value is dead afterwards, something Rust's ownership guarantees but
  the IR does not record (a conservative liveness check, or a verified pass recording
  ownership, is future work).
- **Differential testing.** The harnesses run the C on inputs where the model returns a
  value and compare with the Lean models evaluated on the same inputs (the failures of the
  model are outside the contract, and asserted on the Lean side where wanted). For
  functions with test vectors (the RFC 7748 X25519 vectors in the dalek fork, for
  instance), the same, once their serialisation code compiles. This is the check on the
  trusted part.

## 7b. Phase M: a memory model for the in-place updates

**The gap.** The semantics of the IR is functional: `borrow` reads an element and binds
the setter as the backward function, `appVar back x'` *returns* the updated container,
and the old one is still a value of the environment. The printer renders slices and
vectors as views (a pointer and a length) and the application of the backward function as
a store through the view, so the buffer the old container points to changes too. The two
agree only if nothing reads the old container, or a view aliasing it, after the store.
Rust's borrow checker guarantees it and Aeneas's translation preserves it, but the IR does
not record it and nothing in Lean checks it: this is the one rendering decision of the
printer justified by a property of the source rather than of the IR (`CPrint.lean`,
"Borrows"). Phase M closes it.

**The shape.** A second, imperative semantics of the same IR, `Stmt.execM`, over an
explicit heap of buffers in which the container values are references, and a simulation
theorem: on programs satisfying a decidable ownership discipline checked by the compiler
(like `borrowsOk`), the heap semantics agrees with the unchecked semantics `execU` through
a read-back relation. The printer then renders `execM` clause for clause, and the store
through a view is literally what `execM` does. What stays trusted is the correspondence
between the heap of `execM` and C memory (a buffer is a C array or a `malloc`ed block, a
view is a pointer and a length, assignment copies arrays and shares views), which is
syntactic. The alternative, a C-subset AST with its own memory semantics and a verified
printer into it, is the CompCert-style endgame and is listed last.

### Design

- **Memory values.** `Ty.denoteM σ : Ty N → Type` is `Ty.denote` except that an array, a
  slice and a vector denote a *reference*: `⟨loc, off, len⟩` for a slice, `⟨loc, len,
  cap⟩` for a vector (the capacity is in the C and not in the model, so it lives here),
  `loc` for an array. The ADTs of the closed world are the obstacle: their Lean types are
  the generated structures, with `Vec` fields of the functional type, and their memory
  representation must hold references instead. So the memory value of an ADT is generic,
  a tag and the memory values of the fields (`MemVal`, an inductive in `Type`: scalars,
  tuples, `ctor tag fields`, `arr`, `view`), and the conversions go through the instances:
  `toMem` by `ElimFn.elim` at result type `MemVal` (allowed: `MemVal : Type`), `ofMem`
  by `CtorFn.ctor`. They need two more laws on the generated instances, both provable by
  `cases x <;> rfl` and given as default proofs like `elim_map`, so the OCaml does not
  change: the β-law `elim (ctor v fields) alts = Fn.apply (alt v) fields` and the η-law
  `elim x (the constructors) = x`.
- **The heap.** `Heap σ := Nat → Option (Σ τ : Ty N, List (τ.denoteM σ))`, with `Ty N`
  deriving `DecidableEq`. A buffer holds memory values, so containers of containers
  (`Vec<Vec<u32>>`, a slice of structs holding vectors) are representable, but the first
  version excludes them from the discipline (the printer already prints them; they keep
  the informal argument until M.5).
- **Read-back.** `R heap : (τ : Ty N) → τ.denote σ → τ.denoteM σ → Prop`, by recursion
  on the descriptor: a slice value relates to a view whose buffer segment reads back to
  its list; an ADT relates through `toMem`. Environments relate pointwise on the *live*
  variables; the dead ones (an old container after the store) are unconstrained, which is
  what makes the store sound.
- **Copying.** The C copies arrays and structs on assignment and shares views. `execM`
  does the same with a type-directed `copyM : (τ : Ty N) → τ.denoteM σ → Heap → τ.denoteM σ
  × Heap` (a fresh buffer for an array, the same reference for a view), applied when a
  variable of a container type is read as a value (`letVal`, a tuple or constructor
  argument, a call argument). `arrayUpdate` is then copy-on-write (a fresh buffer with the
  update, as the printer's `r = c; r.data[i] = x`), `sliceUpdate` and the stores of the
  borrows are in place, `vecPush` is in place below the capacity and a fresh buffer plus a
  copy at it (`realloc` may move), `arrayToSlice` is a view into the array's buffer (no
  copy, hence the arrays must be buffers), and the `as_mut_slice` borrow becomes a view
  into the array itself: the copy and the `memmove` the printer does today disappear.
- **The discipline.** `ownOk : Stmt → Bool`, in the style of `borrowsOk`: after
  `appVar back x'` on a slice or a vector, the variable of the container, every variable
  holding a view derived from it (`arrayToSlice`, `sliceIter`, the pattern variables of a
  `borrow` on it) and every variable holding a value built from it are dead in the
  continuation; a view is derived from at most one live container at a time. The compiler
  runs it after `borrowsOk` and reports `aliasing` when it fails. On the output of Aeneas
  it should never fail (the borrow checker already enforced it); the dalek report says
  whether the first version of the discipline is too coarse.
- **The theorem.** `execM_of_execU`: for `s` with `ownOk s`, environments related on the
  live variables, and `s.execU env = some v`, there are `heap'` and `vM` with
  `s.execM envM heap = some (vM, heap')`, `R heap' τ v vM`, and the frame condition: the
  buffers not reachable from the live variables of `env` are unchanged. Strong induction
  on `sizeOf` as for the other two theorems; the loop case uses `loopU.partial_correctness`
  (generated, since `loopU` is an `Option` fixpoint) with the relation as the motive; the
  `switch` case uses `elim_map` and the two new laws.
- **The printer.** `CPrint.lean` renders `execM`: the only visible changes are the
  `as_mut_slice` borrow (no copy), `arrayToSlice` (unchanged text, now justified) and the
  header, which replaces the ownership paragraph by a reference to `ownOk`.

### Steps

| Step | Content | Effort |
|---|---|---|
| M.0 | the discipline `ownOk` and its report; run on the test suite and dalek; this alone turns the informal assumption into an enforced one | 1 week |
| M.1 | `Ty.denoteM`, `MemVal`, the two instance laws with default proofs, `Heap`, `R`, `copyM`; evaluation checks on the hand-written terms | 1 to 2 weeks |
| M.2 | `execM`: the heap semantics of every statement and primitive, with the capacity in the vector views; `#eval` checks against `execU` on the hand-written terms | 1 to 2 weeks |
| M.3 | `execM_of_execU`: the simulation with the frame condition; the loop and `switch` cases last | 3 to 5 weeks |
| M.4 | the printer on `execM`: drop the copy of `as_mut_slice`, rewrite the header; harnesses; dalek | 1 week |
| M.5 | containers of containers in the discipline and the relation | 2 weeks, optional |
| M.6 | the endgame: a C-subset AST with a memory semantics, a verified printer into it, a trusted text printer of the AST | 2 to 3 months, optional |

M.0 is worth doing on its own and first. M.1 to M.4 are about two months and make the
printer's rendering of memory a theorem up to the C correspondence.

M.1 to M.4 were done on 2026-12-14, with a smaller design than the one above (memory values
flat by default, read-back as a function): see the log, "M.1 to M.3 The memory semantics of
the views and its simulation" and "M.4 The printer on the memory semantics".

M.5 was started on 2026-12-15 with the structures and the enumerations which hold a view (the
log, "M.5 The structures which hold a view"), and continued on 2026-12-17 with the vectors
and the slices whose elements hold views ("M.5b The containers of containers") and with the
type parameters of the functions ("M.5c The type parameters which hold views"); the arrays of
elements which hold views, the iterators on them, and the stores into an element of a
container of containers are left.

### Risks

- **The frame condition** is where simulation proofs of this kind spend their time: every
  primitive needs its footprint, and `copyM` allocates. Keeping the heap a plain function
  and the footprints as finite sets of locations, with one lemma per primitive, is the
  known way through; a separation-logic layer would be more than this needs.
- **Views into stack values.** The C views an array through the storage of a local
  variable (`{a.data, n}`); the model boxes every array in a buffer, so the C
  correspondence must identify an array-typed local with a buffer whose lifetime is the
  variable's. Since the IR never returns a view into a local array that outlives it
  (Rust forbids it, `ownOk` enforces the derived-view rule), this is a matter of stating
  the correspondence carefully, not of the proof.
- **The discipline may be too coarse** for some Aeneas output (a container used again
  after a borrow whose backward function was applied, in a shape the borrow checker
  allows but the first `ownOk` does not). The report on dalek after M.0 says how much; the
  remedy is a finer rule, not a different design.
- **Sub-slicing** (`split_at_mut`, range indexing) is not a primitive yet; when it comes
  it creates two views of one buffer, which the discipline must allow as disjoint
  segments. The `off`/`len` in the view representation is there for it.
- **Nested containers** are excluded at first; the `MemVal` representation is designed to
  admit them so that M.5 is an extension of the discipline and the relation, not a
  redesign.

## 7c. The con-agua pilot (2026-12-07)

The alternative to phase M discussed on 2026-12-07: compile the IR to L, the low-level language
of con-agua (https://github.com/leanprover/con-agua), whose compiler to x86-64 is verified
against the Kraken x64 semantics, and so replace the trusted C printer and the C compiler by a
verified path to machine code. The pilot measured the fit on the scalar fragment, in one day.

**What L is** (its `OVERVIEW.md`, `ConAgua/L/{Syntax,Semantics}.lean`). One type, the 64-bit
word, wrapping arithmetic, `mulhi`, no division; locals numbered per function, parameters first;
`if`/`while`/`break`/`return`, calls with several results, `abort`; a fixed set of byte and word
arrays named by static indices, no pointers, no allocation, no structs. The semantics is an
executable Lean function with fuel (`L.run`); the compiler theorem (`compile_correct`,
`ConAgua/Compiler/Main.lean`) is a forward simulation to Kraken's x64, with only the Kraken
semantics, the assembler and a 200-line C harness trusted. Programs are Lean terms (`lfn`
notation) or a text program file (`ConAgua/E2E/Ser.lean`: `fn NAME NPARAMS NLOCALS BODY`, bodies
as S-expressions) which `e2e-l run` interprets and `e2e-l asm` compiles.

**What was built.** `Aeneas/Deep/LPrint.lean` and `#deep_l "file.l" crate` (`CDriver.lean`): a
printer of the scalar fragment of the IR to the text format, with the same shape as `CPrint`
(a destination per statement, fresh locals per binding) and the choices L forces: a value is a
list of words, one per *slot* of its type (a tuple is the concatenation, an ADT a tag then the
fields of every variant, a `ControlFlow` a tag then both payloads); the unsigned scalars of a
width below 64 are masked after `+ - * <<` and casts, the signed ones kept sign-extended (L's
signed comparisons apply) and re-extended, `>>` on them is the arithmetic shift computed as
`((x + 2^63) >> k) - (2^63 >> k)`; `/` and `%` call binary long divisions `__udiv64`/`__urem64`
emitted with the program; a loop is `while true` over the state's locals with `brk` on `done`; a
call puts its results in fresh locals; functions return their value's words. This is
`Stmt.execU`, as for the C. Not covered: arrays, slices, vectors (the arena of phase M), 128-bit
scalars (two words and `mulhi`), signed division, generic instances, recursive types.

**Results.**

| Check | Outcome |
|---|---|
| con-agua's L interpreter and compiler, built alone | 114 modules, 1.5 min; the checker's proofs are not needed |
| modinv (6 functions) on L's reference interpreter | `inv_mod 3 = 1431655764`, `pow_mod 2 10 = 1024`, `10 2 = 100`, 5 checks right |
| hand-written terms: 14 of 31 in the fragment; 10 checks (u32 masking, i32, pairs, `Option`) | all right |
| loops crate: 41 of 77 in the fragment (60 of 77 in C); 7 checks | all right |
| `e2e-l asm` on modinv | 382 lines of x86-64, assembled to an ELF object by clang (not run: x86-64 Linux only) |
| proof of `mul_mod` with con-agua's recipe (`vcgen`, `finish`), remainder routine assumed | done, with the state frame |
| proof of the loop body of `pow_mod` (ifs, two calls, five results) against a model | done on the first attempt |

**Findings.**

- *The tooling is usable as a library.* The L part is separable, builds fast, has a text
  interface, an interpreter and a compiler to assembly, and the proof framework (`vcgen` over
  the deep semantics, `grind` with the `lang_grind` vocabulary) works on our printed programs
  as it does on theirs. The recipe has conventions one must follow: the frame on the locals is
  `LocEq s' s₀`, not `s'.loc = s₀.loc` (a pattern creates the terms `grind` needs); `finish` is
  the last tactic of a `sym` block; the memory frame through result stores needed one lemma
  (`St.setLocs_mem`). The first proof took an hour of such friction, the second ten minutes.
- *The printer is a day's work for the scalar fragment*, and two bugs it had (the binding order
  of parameters and of tuple patterns) were caught by the interpreter battery, not by the
  modinv values, which were right by coincidence: the differential tests must cover functions
  with several parameters of different roles.
- *What L lacks costs exactly what was predicted.* Division is a library routine whose proof is
  a 64-iteration loop invariant (assumed here). Narrow scalars are masks and sign extensions,
  cheap to print and each a lemma to prove. Arrays and vectors are the real gap: every
  function of dalek takes and returns field elements (`[u64; 5]` inside structs), and L has no
  values of that kind, so the IR to L compiler needs an arena, a word array with a stack
  pointer, and the discipline of M.0 to copy and free; that is the memory-model work of phase M
  (M.1 to M.3), done against L's semantics instead of an `execM` of our own, and it is also
  where L's "no allocation" meets `Vec`.
- *The theorem to prove is the natural one.* For a printed function `f` and its IR body `s`:
  `s.execU env = some v → ∃ fuel, L.run prog fuel "f" (words env) mem = .ok (words v, mem)`. The
  loop case needs the fuel to be summed along the run, which is why con-agua states partial
  correctness with fuel universally quantified; our `loopU` is a least fixpoint and the
  statement above is the one `loopU.partial_correctness` proves. A verified `LPrint` is a
  compiler theorem of the size of `compile_correct` plus the slot layout.

**Assessment.** Positive on the three criteria that could be settled in a day: separability,
the proof recipe, and the fit of the unchecked semantics with L's wrapping words. Open: the
arena, which no pilot on scalar code can measure, and the x64 run, which needs a Linux machine.
The recommendation stands: phase M targets L (an arena in a word array, `IR → L` as a verified
compiler against `L.run`), with the C printer kept as the portable backend; the next step is
the array fragment, a bump-allocated arena for arrays and slices with the field arithmetic of
dalek as the yardstick, before any proof. The artifacts are in `build/examples/conagua-pilot/`
(the programs, the assembly, the proofs and a README with the commands).

**The definitions of L in this repository** (same day). A Lake dependency on con-agua is not
possible (it requires con-ron, which requires a fork of Aeneas under the package name
`aeneas`, which clashes with ours), and a submodule would couple the repositories without
giving Lake anything. So `ConAgua/L/Syntax.lean`, `ConAgua/L/Semantics.lean` and
`ConAgua/E2E/Ser.lean` (the text form) are vendored as `Aeneas/Deep/L/{Syntax,Semantics,Ser}.lean`
at the pinned commit `3ae9fec6` (2026-12-04), with only their module paths rewritten;
`Aeneas/Deep/L/VENDORED.md` records the pin and `scripts/check-vendored-l.sh` diffs the copies
against upstream (from a clone or from GitHub). A theorem of ours about this `L.run` composes
with con-agua's `compile_correct` while the copies are identical, which the script checks: the
same kind of small, explicit trust step as "the C printer renders `execU`". The copies build
on our toolchain (rc2 of theirs), and `Aeneas/Deep/Tests/L.lean` parses and runs the programs
`LPrint` prints from the hand-written terms inside Lean, with `#guard`s on their values: the
L fragment is now tested in the library's own build, without con-agua's binaries.

## 7d. Phase L: verified compilation of the IR to L

The goal: replace the trusted C printer and the C compiler by a verified path to machine
code. A Lean function `compileL` from the IR to the vendored syntax of L (`Aeneas/Deep/L/`),
with a theorem against the vendored `L.run`, composed with con-agua's `compile_correct` (a
theorem about the same `L.run`, as long as `scripts/check-vendored-l.sh` passes) and with
`Compile.compile_execU`. What stays trusted: the Kraken x64 semantics, the assembler and the
200-line harness (con-agua's trust base), the vendoring diff, and what every Aeneas proof
already trusts (the extractor, the library models). No C compiler, no printer.

### The statement

For a crate compiled to the program `prog`, and a function `f` with IR body `s` over the
parameters `Γ` and the output `τ`, at an instance (closed types):

```
s.execU env = some v →
  ∃ fuel, L.run prog fuel "f" (words Γ env) mem = .ok (words τ.value v, mem')
```

`words` is the slot encoding of the pilot (a scalar is one word, a tuple the concatenation,
an ADT a tag then the fields of every variant, a `ControlFlow` a tag then both payloads),
`mem'` is `mem` outside the arena (L.4). This is the *total* direction, the one the C contract
has: a run of the model which returns a value is a run of the machine which returns it, given
enough fuel. con-agua's own theorem is the partial direction (the machine returned, so the
model agrees); ours needs to *produce* the fuel, which is what fixes the proof structure
below. Composed with `compile_execU`: `f args = ok v → ∃ fuel, L.run prog fuel "f" … = ok
(words v)`, and with `compile_correct`: for any fuel `N` at least that one, the machine run
either declines (`rdx = 1`, not enough resources) or returns the words of `v`.

### Design

- **The AST, not the text.** `compileL` produces `L.FunDecl`s; the text `#deep_l` writes is
  the vendored serialisation, and the round trip `parseProgFile (serProgFile p) = .ok p` is
  a lemma of ours (both sides are vendored), so the text is not a trusted step. `LPrint`
  becomes `serS ∘ compileL`.
- **Locals.** Parameters first, one local per slot; every binding of the A-normal form gets
  fresh locals; an expression of the IR compiles to an L expression, except a pure call
  (L calls are statements), hoisted into a `call` with fresh result locals before it.
- **Scalars.** As the pilot prints them: masks for the unsigned widths below 64, sign
  extension for the signed ones, the arithmetic shift as `((x + 2^63) >> k) - (2^63 >> k)`.
  One lemma per operation and width, `wordOf (op.denoteU ty a b) = norm ty (eval op a b)`,
  proved by `bv_decide` (the scalars are bit-vectors underneath). Division and remainder
  call `__udiv64`/`__urem64`; their specification is first a hypothesis of the theorem, then
  a proof about those two L programs (a 64-iteration loop invariant, a week).
- **ADTs.** Three laws on the generated instances, each a default proof as `elim_map` is,
  so the OCaml does not change and the crates are regenerated once: the β-law
  `elim (ctor v fields) alts = alts_v fields` (on `CtorFn`, `rfl`), the projection law
  `proj f x = elim x (the alternatives selecting field f)` (on `ProjFn`, `cases x <;> rfl`),
  and `elim_map` (have). `words` of an ADT value is `elim` at the result type `List Word`;
  a `switch` compiles to tag tests on the words, and its correctness comes from `elim_rel`
  (the naturality trick of `Unchecked.lean`), a `ctor` from the β-law, a `proj` from the
  projection law.
- **Loops.** `while true` over the state's locals, `brk` on `done`, as the pilot prints.
  The proof uses `loopU.partial_correctness` (generated, since `loopU` is an `Option`
  fixpoint): the motive "a run of the `while` from the state's words returns the words of
  the value, for some fuel" is preserved by one iteration.
- **Calls and fuel.** The semantics of a call in the IR is the callee's *model*
  (`FunRef.impl`), so the theorem of a function assumes, for each callee, that the program
  refines the callee's model (`impl g args = ok v → ∃ fuel, L.run prog fuel "g" … = ok
  (words v)`). The crate theorem discharges them in a topological order of the call graph,
  which the compiler checks: recursive functions are outside the fragment at first (the
  loops of the translation are not recursive: `f_loop` calls `f_loop_body`); fuels are
  combined by fuel monotonicity (`exec p n s = ok r → n ≤ m → exec p m s = ok r`, con-agua's
  `FuelMono.lean`, vendored or reproved).
- **The arena (L.4).** L has no values of array type and no allocation: one word array
  `HEAP` with a global `TOP` is a bump allocator, never freed. A value of array type is one
  word, the offset of its block; a slice two words (offset, length), a vector two as well (the
  model has no capacity). The first version has **value semantics by copying**: `arrayUpdate`,
  `sliceUpdate` and the backward functions of the borrows allocate a fresh block and copy
  (`copy64`, a block primitive of L), `vecPush` copies into a larger block. No aliasing, no
  in-place store, so no ownership invariant: the read-back relation (the words and the heap
  of a value denote the IR value) is the whole simulation, and the frame is "the blocks
  below `TOP` before the call are unchanged". The cost is a copy per update (five words for
  a field element, thirty-two for a byte array: comparable to passing by value in C) and
  quadratic vector building, acceptable for the crypto kernels; in-place stores under the
  M.0 discipline come after, as an optimisation with its own refinement proof (L.5). The
  theorem gains an arena bound: `∃ N, ∀ mem, N ≤ free mem → ∃ fuel, …` (the bound fixed by
  the arguments), exhaustion being an `abort` of the program.
- **Instances.** As for the C printer: a generic function is compiled at each instance the
  crate reaches, with the type variables resolved; the theorem is per instance.

### Steps

| Step | Content | Effort |
|---|---|---|
| L.0 | the round-trip lemma of the text form; fuel monotonicity (vendor `FuelMono.lean` or reprove); the three instance laws with default proofs, crates regenerated | 1 to 2 weeks |
| L.1 | `compileL` to the AST, replacing the text printer; `words`; the crate compiler with the call-graph order and the instances | 2 weeks |
| L.2 | the expression theorem: `evalE (compileExpr e) locals = words (e.denote env)`, the scalar lemmas by `bv_decide` | 2 weeks |
| L.3 | the statement theorem (strong induction, the loop case by `partial_correctness`, the calls by the callee hypotheses) and the crate theorem for non-recursive call graphs; division assumed, then proved | 4 to 6 weeks |
| L.4 | the arena with value semantics: the read-back relation, the block primitives, the frame; dalek's field arithmetic as the yardstick | 6 to 8 weeks |
| L.5 | in-place stores under the M.0 discipline (a refinement of L.4), recursion (the partial direction by induction on fuel, or a call-depth measure), 128-bit scalars as two words with `mulhi`, signed division | open |
| L.6 | the driver: `#deep_l` with the crate theorem instantiated, the x64 step with con-agua's tool, differential tests on an x86-64 Linux runner with con-agua's harness | 1 week |

L.0 to L.4 are about four months. L.1 to L.3 deliver the scalar fragment with a full
machine-code theorem, which is already a result (modinv end to end); L.4 is what dalek needs.

### Risks

- **Fuel bookkeeping** in the total direction: every lemma carries an existential fuel and
  the compositions need monotonicity; the recipe is to state the statement theorem with a
  universally quantified "enough" fuel (`∀ n ≥ n₀`) rather than `∃ n`.
- **Recursion** is excluded at first; if a crate needs it, the partial direction (by
  induction on L's fuel, con-agua's own style) is the fallback, and the total direction
  can then be recovered from a termination argument on the model.
- **The arena bound** in the theorem is new: a caller must know how much heap a function
  needs, which the compiler can compute for loop-free code and only bound for loops.
- **con-agua drift.** The pin is a commit; moving it is a re-vendoring plus the check
  script; L is stable by their own account (an ad hoc language that serves one program).
- **Toolchains.** The copies build on our rc2; a future divergence is a rebase of two files.

## 8. Phase A log

### A.1 Primitive nodes (2026-11-11)

Done. The AST has first-order nodes with a fixed denotation for the scalar and boolean
primitives: `scalarBinop (op) (ty)` (`+ - * / % <<< >>> &&& ||| ^^^`), `neg`, `bitNot`,
`cast`, `castFromBool`, `boolBinop` (`&& || ^^`), `boolNot`, `bne`, `uscalarLit`,
`iscalarLit`, `boolLit`, `unitLit`, and `Cond.not` for `if ¬ c`. The denotation tables
(`ScalarBinop.denote`, `ScalarTy.cast`, …) are written with the very notations the shallow
printer prints, so the `rfl` theorems hold unchanged. `ScalarTy` (`u UScalarTy | i IScalarTy`)
is the first piece of the type-descriptor language.

Two elaboration facts recorded on the way: `¬ b` in a boolean position is
`decide (¬ b = true)` and `if ¬ b` is `ite (¬ b = true) (instDecidableNot …)`; `x != y` is
`bne`, not `decide (x ≠ y)`.

Deep mode was enabled on five more Lean-only tests (CastSigned, Scalars, BoolCmp,
OverflowingOps, UintDivOps) to cover the operators; all fifteen deep-enabled modules build.
Still printed as shallow leaves: wrapping/unchecked operation modes other than the checked
one (the standard-library `wrapping_*` functions are calls, handled by A.4), `Array.to_slice`,
raw-pointer casts, char/string literals, and const-generic variables.

### A.2 Closed world of types (2026-11-11)

Done. The AST is now indexed by *type descriptors* rather than by Lean types:
`Expr N σ Γ τ` with `N` a per-crate enumeration of the type names (`TypeName`, printed at
the start of the deep section with a `TypeNames N` instance giving the Lean type and the
variants of every name), `σ : TyEnv` the interpretation of the type and const-generic
binders of the definition, `Γ : List (Ty N)`, `τ : Ty N`. The descriptors (`Ty N`: var,
scalar, bool, char, unit, str, tuple, adt with type and const-generic arguments, array,
slice, result, controlFlow, arrow) are plain data, so a consumer of a deep term can read
the type of every variable and sub-term. The environments (`Env N σ Γ`), variables and
patterns are indexed by descriptors too; patterns gained `tuple` (one sub-pattern per
component, so that each component is bound at its own descriptor).

New nodes: `tuple`, `ok`, `fail`, `continue_`, `break_`, and the ADT nodes `ctor`,
`proj`, `match_`, indexed by a type name and denoting through generated `CtorFn`,
`ProjFn`, `ElimFn` instances (one per variant / field / type). The three ADT nodes carry
the instantiated field types together with a proof that they agree with the declaration;
the printer emits `rfl`, so the denotation reduces by iota and the `rfl` theorems are
unchanged. (Substituting the type arguments into the declared field types inside
`Expr.denote` would have required a propositional substitution lemma, hence a cast.)
`Ty.denote` is reducible so that the `Decidable`/`BEq` instances of the comparison nodes
are still found by instance resolution.

Types the descriptors can not express (trait-associated types, raw pointers, types with
trait clauses, `State`, `Error`, …) are *escaped into type variables*: the printer prints
each body twice, a first pass collecting the escaped types, which are appended to the type
environment printed in the header (`⟨[T, inst.Item], [N]⟩`). This keeps the descriptors
closed (decidable equality, no Lean type inside) without losing coverage. The closed world
includes all type declarations except tuple structs (tuples) and types with trait
clauses; variants are described for local inductives and for a whitelist of builtin
types whose Lean model mirrors the Rust declaration (`Option`, `Ordering`,
`core.ops.range.Range`, `core.ops.control_flow.ControlFlow`): the other builtins
(`alloc.vec.Vec` has a single `slice` field in Lean) are opaque in the closed world.

Results on the test suite: all fifteen deep-enabled modules build; no escape hatch was
added, the struct patterns, matches, constructors and projections of the tests are all
first-order (Hashmap: 22 `ctor`, 8 `match_`, 25 `proj`, 1 `shallow`). The deep sections
cost more elaboration than before (Loops: 12 s against 4.4 s), to be looked at if it
becomes a problem (the `rfl` proofs of the ADT nodes each evaluate the field types). The
literal bound proofs are now `by decide` (the `first | decide | scalar_tac` form produced
an unused-tactic warning per literal, 2971 in dalek).

Not done yet, from the plan: the lawful decomposition `cases : T → Σ i, HList (fields i)`
with its law (to be added to `ElimFn` when phase D needs it).

### A.3 Closed world of functions and globals (2026-11-11)

Done, with the same design as A.2: per crate, `FunName` and `GlobalName` enumerations
with `FunNames FunName TypeName` and `GlobalNames GlobalName TypeName` instances, giving the
signature of every function (descriptors over its parameters) and its shallow
implementation at any interpretation of the parameters (`| FunName.list_nth, ρ =>
@list_nth (ρ.types.getD 0 Unit)`), and the type and value of every global. `Expr` is now
`Expr N F G σ Γ τ`; the new nodes are `call f targs cargs inputs output h₁ h₂ args` (a
call to a function of the crate applied to all its arguments, the instantiated signature
carried with `rfl` proofs as for the ADT nodes) and `global g targs cargs τ h`.

The tables are `defs : FunName → FunDef TypeName`, one record `⟨sig, impl⟩` per
function: the first version had separate `sig` and `impl` methods, and on curve25519-dalek
(1,562 functions) the elaboration of the `impl` table timed out, every arm's expected type
unfolding the 1,562-arm `sig` table. The enumeration constructors are the Lean names with
the non-identifier characters replaced (`edwards.EdwardsPoint.«x86_64-tables»` →
`edwards_EdwardsPoint__x86_64_tables_`); promoted constants (not extracted, their reads
are inlined) are left out of `GlobalName`.

In the closed world: the local functions (including the loop and loop-body functions and
the opaque ones) and globals without trait clauses whose signature can be described. Out
of it, and still leaves: the builtin functions (standard-library models, the A.4
`PrimName` table), the functions with trait clauses (their calls pass instances), trait
methods called through an instance (`inst.method x`, including the calls to concrete
impls, which the pure AST represents as `TraitMethod` calls; resolving them to the impl's
function is the `ImplName` work left for the monomorphization of phase B), and partial
applications. The per-crate deep table `deepImpl` and the assembled theorem of the plan
are not generated: they are only needed by the compiler proof, and will be generated when
phase D fixes their statement.

### A.4 Primitives (2026-11-12)

Done. Type names are now `TypeRef N := builtin (b : BuiltinTy) | crate (T : N)` and
function names `FunRef F := prim (p : Prim) | crate (f : F)`, so that the library can
describe, independently of any crate, the standard-library types it models (`BuiltinTy`:
`Option`, `Vec`, `Range`, `Ordering`, with their variants and the constructor/projector/
eliminator instances for the three inductive ones) and the primitive operations (`Prim`,
with `Prim.def : Prim → FunDef N` giving the signature and the implementation): the
builtins of the translation (`lift`, `Array.index_usize`, `Array.update`,
`Array.index_mut_usize` and the slice versions) and a first set of standard-library
functions (`Array.repeat`, `Array.to_slice`, `Slice.len`, `Vec.len`, `Vec.push`,
`Vec.new`). The printer maps the Lean names of the builtin types and functions to these
enumerations (`builtin_type_refs`, `prim_table`); the pure builtins are matched directly
on their identifiers, their signatures being built from the generic arguments. A
primitive's Rust trait clauses (`Clone` for `core::array::repeat`) are ignored, as the
Lean models don't take the instances.

Three things found on curve25519-dalek on the way: the denotation of a type variable must be
a reducible lookup (`tyAt`, not `List.getD`) for the `Decidable`/`BEq` instances of the
comparison nodes to be found when the compared type is an escaped type (a `String` here);
the bodies printed through the escape hatch must be annotated with their shallow type
(the auto-parameters of array literals do not see through the denotation of a descriptor);
and a builtin unit struct (`alloc::alloc::Global`, passed as a type argument to the
`IntoIterator` impl of `Vec`) must keep its Lean name rather than become `.unit` like the
tuple structs.

Still leaves, by frequency in dalek: the iterator adapters (`Range::next`, `rev`,
`step_by`, `into_iter`, `next` through clauses), `Into::into`, `Vec` indexing through
the `Index`/`IndexMut` impls (a trait clause on the index type), `core::mem::replace`,
`Option::map`, `copy_from_slice`, `Clone for [T; N]`, the `subtle` crate's trait methods.
Extending `Prim` is a matter of adding a constructor, its `Prim.def` and the table entry;
the trait-method calls are for the monomorphization of phase B.

Results of phase A on curve25519-dalek (`Deep.lean`, 117,000 lines, builds in 3 min 20 s,
no error, no warning): 1,912 theorems; 6,697 `call` nodes (2,259 of them primitives), 292
`global`, 478 `ctor`, 348 `match_`, 979 `proj`; 1,404 function leaves left (8,101 before
phase A), 5 escape hatches (unchanged), no escaped type. On the test suite: 15 modules,
all green; the Loops module (109 theorems) builds in 16 s.

## 9. Phase B log

### B.1 The IR, its interpreter, the compiler and its proof (2026-11-16)

Done, in `backends/lean/Aeneas/Deep/IR.lean` (the IR), `Compile.lean` (the compiler),
`CompileCorrect.lean` (the correctness theorem, i.e. the core of phase D, which turned out
to be within reach once the IR was fixed) and `Report.lean` (the coverage report).

**The IR.** A first-order imperative language in A-normal form, with the typing discipline
of the deep AST (descriptors over the closed world, store `Env N σ Γ`):

- `IExpr`: the pure, C-expressible expressions (variables, literals, the pure scalar and
  boolean operations, `c ? t : e`, tuples, constructors, projections, pure calls and
  globals, the loop-control values `continue_`/`break_`);
- `Stmt`: `pure e`, `ret e`, `fail`, the block-scoped bindings `letVal e p k` (pure
  expression), `letStmt s p k` (the value of a statement computing a value: an `if` or a
  `switch` whose branches return) and `bindStmt s p k` (the monadic bind of a fallible
  statement), the fallible primitives `call`, `global`, `scalarBinop`, `neg`, `assert`,
  `ite`, `switch` (one branch per variant, binding the fields), `loop p init body`.

Two decisions differ from section 2 of the plan, both in favour of a smaller verified
part:

1. **No mutable typed store, no flattening.** Variables are bound once (block scoping,
   as C locals), the only mutation a C realisation needs being the update of the loop
   state at `continue`; tuples stay tuple values (the printer maps them to structs).
   The IR is thus a *sublanguage* of the deep AST with an explicit separation of pure
   expressions and effectful statements, which is exactly the contract the printer
   needs, and the store invariant of the proof is trivial (same environments).
2. **The semantics reuses `Std.loop`.** `Stmt.exec : Stmt N F G σ Γ τ → Env N σ Γ →
   τ.denote σ` is structurally recursive; `loop` denotes `Std.loop` applied to the
   interpretation of the body. The correctness theorem for loops is then a congruence,
   not a fixpoint induction.
3. **No monomorphization in the verified part.** The compiler and its proof are generic
   in the type environment `σ` and the descriptors: the `call` nodes carry their
   descriptor arguments, and instantiation is the printer's concern (it prints one C
   function per reachable instance, with `Stmt.calls` listing the call sites).

**The compiler** (`Compile.compile : Expr N F G σ Γ τ → Except Unsupported (Stmt N F G σ Γ τ)`)
recognises the first-order fragment: `compileExpr` for the pure fragment, `compileStmt`
for the monadic spine (a `bind`/`let` of an `if` or a `match` computing a value becomes a
`bindStmt`/`letStmt`, `loop (lam …) init` becomes `loop`, `ok`/`fail` become returns).
Shallow leaves, lambdas, applications and the escape hatch are reported as `Unsupported`
with their reason (the tag of the leaf, so that the report lists the missing primitives).

**The theorem** `compile_correct : compile e = .ok s → s.exec env = e.denote env`, by
strong induction on `sizeOf e` (the structural recursion of theorems over the mutual
inductive families is not accepted by Lean, nor is well-founded recursion on them inferred
automatically; the generated `sizeOf_spec` lemmas plus `omega` make the size induction
cheap). The proof is one tactic macro per node: unfold the compiler, case on the results
of the recursive calls, unfold the two denotations, rewrite with the induction hypotheses.
No `sorry`, no axiom beyond the standard ones.

**Coverage.** `#deep_report` runs the compiler on every `f.deep` of the environment (by
`whnf` under the binders of `f.deep`) and lists the unsupported terms by reason. On the
test suite (the 15 deep-enabled modules, 460 deep terms, reported module by module since
the modules cannot be imported together; the hand-written terms of `Aeneas/Deep/Tests.lean`,
which every report also counts, are excluded from the numbers), 264 compile; the rest
are the closures (`lambda`, 37), the `Vec` indexing through the `Index`/`IndexMut` impls
(13), the escape hatches (`shallow`, 6), the calls through trait clauses and to trait
impls (about 17), and a tail of standard-library leaves (`cast_signed`, `wrapping_sub`,
`is_multiple_of`, `div_ceil`, `Result::is_ok`, the `u32::MAX`-style globals, literal
leaves). On curve25519-dalek (1,912 deep terms), 1,132 compile after the tuple-struct fix
below (1,007 before it), the blockers being the iterator adapters (`Range::next` 127,
`Rev::next` 40, `StepBy::next` 20, `into_iter`/`next` through trait clauses about 120,
`slice::Iter::next` 17), the `Array` literals (59), `Into::into` (32), the `subtle` trait
methods (`conditional_negate` 18, `ct_eq` 7), `Clone for [T; N]` (17), `as_mut_slice`
(17) and `@getTarget` (15).

The constructors of tuple structs (`FieldElement51(…)`, `RistrettoPoint(…)`, …, about 100
sites on dalek) were printed as leaves: fixed, they are tuples (a single field being the
field itself), the component types being the instantiated field types of the declaration
(a first version passed the struct type itself as the expected type of the array literals
inside, which broke 16 functions of dalek with an internal error of the shallow printer;
the final translation has no error and the 1,912 theorems build).

Tests: `Aeneas/Deep/Tests.lean` compiles the hand-written terms (all but the two returning
closures) and checks the interpreter against the shallow functions on sample inputs
(`Result` is an interaction tree, observed with `Result.reducesTo` under `native_decide`).

Found on the way: `Result` is `ITree RustEffect`, so results have no decidable equality
and are compared by observation; `native_decide` and `#eval` on the deep terms need
`public meta import` of the modules under the module system; the dalek trial moved from
the session scratchpad (purged by the system after three days) to `build/dalek-trial/`
(git-ignored), with the fork's Lean project now at `curve25519-dalek/lean` and its
`lakefile.lean` pointing `aeneas` at this checkout.

## 10. Phase C log

### C.1 Borrow idioms (2026-11-16)

Done, in the same modules as phase B (`IR.lean`, `Compile.lean`, `CompileCorrect.lean`),
with two new primitives in `Basic.lean` and a printer change.

**The data.** On curve25519-dalek the 194 applications of a variable are all applications
of backward functions: 59 come from the array and slice `index_mut` primitives
(`conditional_assign`/`conditional_swap` on the limbs, `square2`, `zeroize`, …), a few from
`Vec` indexing (a leaf until now), and about 40 from the crate's own `IndexMut` impls
(`Scalar52::index_mut`, `Scalar29::index_mut`, used by `from_bytes` and `from_bytes_wide`),
which return a closure built by the callee. The shape is always the one of section 3:
`bind (call indexMut [v, i]) (tuple [x, back]) …; let_ (app (var back) x') …`, the
container `v` being a variable, a projection or a global, the index a variable or a
literal; `back` is applied once per path (the branches of an `if` may each apply it).

**The lowering.** Rather than a separate rewriting pass on the deep terms (which would
have to remove `back` from the typing context, hence rename every variable), the IR gets a
statement and an expression:

- `Stmt.borrow m targs cargs inputs h₁ h₂ args p k`, for `m : MutIndex` (`array`, `slice`,
  `vec`), with the arguments and the proofs of the `call` node it replaces. Its semantics
  reads the element and binds, through the pattern `p`, the pair of the element and of the
  *setter at the index* as the backward function (`MutIndex.borrow`); the continuation `k`
  is typed in the same context as the deep term (the closure variable is still bound, to a
  closure of a known shape).
- `IExpr.appVar f a`: the application of a variable bound to a closure.

The compiler recognises `bind (call (prim indexMut) …) p k` (an inner `match` in the
`bind` arm, see below) and `app (var f) a`. A C realisation renders `borrow` as the read
`x = v[i]` and `appVar back x'` as the store `v[i] = x'` (in place when the old value of
`v` is dead, a copy otherwise: the printer's decision, section 7).

**The lemma.** `MutIndex.borrow_eq`: the borrow *is* the `index_mut` primitive. For arrays
and slices this is reflexivity, since `Array.index_mut_usize v i` is defined as
`do let x ← index_usize v i; ok (x, set v i)`; for `Vec` it is the monad laws
(`Vec.index_mut` goes through the slice). The correctness proof of the `bind` case
rewrites with it; the trusted part gains nothing beyond "`Array.set` is the store", which
it needed for an update primitive anyway.

**The closure discipline.** The correctness theorem does not care what a closure variable
is used for, but the printer does: `Stmt.borrowsOk` checks, with a list of marks for the
context, that the closures of a body are only the backward functions bound by a `borrow`,
and are only applied (`appVar`), and that the result of an `index_mut` primitive is
bound by a `borrow` (not by a plain `bindStmt`, not returned). `compile` runs it after
`compileStmt` and reports `closureVar`. The pattern of a `borrow` can be `(x, back)`,
`(_, back)` or `(x, _)` (`Pat.borrowMarks`).

**The printer.** `Vec::index` and `Vec::index_mut` at the `SliceIndex<usize, [T]>`
instance become the primitives `vecIndex`/`vecIndexMut` (modelled at that instance, so a
call at another instance, a range, stays a leaf: `prim_required_impl` and
`prim_impl_matches` in `ExtractDeep.ml`); their single type argument is the element type.
The second half of a borrow through a field, `let v := back x'; ok { self with slots := v }`,
was a leaf too (a partial structure update): it is now a constructor node whose other
fields are projections of the initial value, which is what the elaborator makes of the
update (so the `deep_eq` theorems are still reflexivity).

**Coverage** (same counting as phase B, the hand-written terms excluded). Test suite:
276 of the 460 deep terms compile (264 after phase B); the applications of backward
functions are all gone, the remaining failures of the borrow-heavy modules being the
closures returned by the crate's functions (`lambda`, 40), `core::mem::replace`, the
`usize::MAX` global and the standard-library leaves listed in section 9. On
curve25519-dalek, 1,144 of 1,912 (1,132 after phase B): no `application` is reported any
more; the 4 `closureVar` are `Scalar52::from_bytes`/`from_bytes_wide` and their `u32`
twins (the crate's `IndexMut` closures), the 4 `lambda` are the two `IndexMut` impls and
the two `square2` (a `for x in self.0.iter_mut()` loop whose state carries a closure).
The gain on dalek is small because the functions using borrows mostly use iterators as
well: the blockers are now the iterator adapters (`Range::next` 127, `Rev::next` 40,
`StepBy::next` 20, `into_iter`/`next` through trait clauses about 120, `slice::Iter::next`
17), the `Array` literals (59), `Into::into` (32), the `subtle` trait methods,
`Clone for [T; N]` (17), `as_mut_slice` (17) and `@getTarget` (15).

**What is left for closures.** The backward functions returned by the functions of the
crate (6 definitions on dalek, about 40 call sites; `list_nth_mut`-style functions and
the loops returning borrows in the test suite): either phase E, or a split of such a
function into a getter and a setter derived from its deep term (sound only if the body
is re-run for the setter, which the ITree semantics does not equate with the single run
unless the body is effect-free: not pursued).

The compiler reports the first failure of a body (the bound term before the
continuation), so that the reasons of the report stay comparable with phase B.

Found on the way: Lean's `split` on a `match` whose discriminant is a variable
generalises the variable (the proof scripts unify with the goal instead of naming it);
a first compiler arm whose pattern looks inside a sub-term (`bind (call (prim …) …) p k`
before `bind e p k`) leaves the generic arm without an unconditional equation lemma, so
`simp only [compileStmt]` can no longer unfold `compileStmt (bind e p k)` for an abstract
`e` (hence the inner `match e, compileStmt e with` in a single `bind` arm, which `split`
handles while keeping `e` abstract); the equation lemmas of the compiler are generated on
first use and now cost about ten seconds, charged to the heartbeats of the theorem which
triggers them (`maxHeartbeats 1000000` in `CompileCorrect.lean`); `Array.set` must be
qualified (`Std.Array.set`) in the IR, the root `Array.set` being Lean's.

## 11. Phase P log

### P.1 The trusted C printer (2026-11-16)

Done, in `backends/lean/Aeneas/Deep/CPrint.lean` (the printer, about 700 lines of plain
Lean, no proof) and `CDriver.lean` (the `#deep_c "file.c"` command), with the differential
test `Aeneas/Deep/Tests/C/` (`harness.c`, `run.sh`).

**Shape.** `printFunction name e` compiles the deep term `e` (`Compile.compile`) and prints
the IR as one C function; the driver runs it on every *closed* deep term of the
environment through the Lean interpreter (`evalExpr`: the IR value never leaves Lean,
the printer is an ordinary function on `Stmt`) and assembles the translation unit: a
prelude (the `<stdint.h>` scalars, `unit_t`, the error codes), the struct definitions
collected on demand in dependency order, the prototypes of every callee, the functions.
The tables of the crate (`FunNames`, `GlobalNames`) are parameters of the type of every
deep term but the printer never consults them (the call nodes carry their instantiated
signatures), and they may be noncomputable (dalek's shallow functions call axiomatized
externals): the driver casts the term to the type with computable stand-ins
(`unsafeCast`, sound because the constructors do not store the parameters) and evaluates
with `safety := .unsafe`. The C names of the functions, globals and types are the names
of the constructors of the generated enumerations (`deriving Repr`, now emitted by
`-deep`); the driver derives the name of a definition from its Lean name with the same
sanitisation, relative to the crate namespace (the namespace of the enumerations).
Printing is in continuation style: a statement receives a *destination* for its value
(`return` through the out-parameter, `return` of a pure value, an assignment, nothing),
pure expressions are rendered to C expressions and may emit statements first (the
application of a backward function, an `if` expression with effects, `Array::repeat`).

**What is trusted** (the list at the top of `CPrint.lean`, section 7 of this plan):

- *Types.* Scalars to the fixed-width C types (`usize` to `size_t`, 128-bit scalars to the
  `__int128` extension; 64-bit target assumed); `Unit` to a byte; tuples and the ADTs of
  the closed world to structs, with a tag and a union of field structs for the types with
  several variants; `Array α n` to a struct holding a C array, so that assignment copies;
  `Slice α` and `Vec α` to pointer-and-length *views*; `ControlFlow` to a tagged union.
  Type variables (the printer handles monomorphic terms; a call to a generic callee gets
  a mangled prototype), recursive types (a C realisation needs boxing), opaque types,
  strings and closures as values are refused and reported.
- *Calling convention.* `Result τ` functions return an error code and write their value
  to `*out` (none for `Result Unit`); pure functions return their value; globals are
  nullary functions; calls propagate the code.
- *Primitives.* `__builtin_*_overflow` for the checked arithmetic; explicit checks for
  the divisor (and `MIN / -1`; `MIN % -1` is `0` as in the model), the shift amount
  (computed in the unsigned type), the index; casts are C casts (two's complement);
  `update`/`push` copy an array and write a slice or a vector in place; vectors grow with
  `realloc` and are never freed.
- *Borrows.* A `borrow` reads the element after its bounds check and records the
  container and the index; `appVar back x'` copies the container (arrays) or writes in
  place (slices, vectors) and stores the element. For the views the old value is updated
  too: the realisation assumes, as Rust guarantees, that it is dead.

**Differential tests.** `run.sh` generates the C of the hand-written terms of
`Tests.lean`, compiles it with `harness.c` and runs the values the Lean tests check
(`reducesOn`/`execOn`): all 18 checks pass (checked arithmetic and its overflow, the
recursion of `i32_id`, the loop of `sum`, matches on `Option`, structures, the array and
vector borrows with their bounds checks). `run_loops.sh` does the same on the generated
`loops` crate (`harness_loops.c`, expected values from the Rust source): 10 checks pass
(the `while` loops with their tuple state, the sums with mutable and shared borrows, the
overflow of `sum 100000`, `clear` on a vector updated in place, the loops ignoring their
input borrow, `copy_carray` with its array literal constant provided by the harness since
array literals are still leaves).

**On the generated crates.** The test crates print and compile (`clang -std=c11 -Wall`,
no warning): `loops` 59 of its 77 closed deep terms (the others: closures, the recursive
`List` type, the array literal constant), `loops_rec` 54 of 70, `demo` 22 of 24,
`scalars` 27 of 60 (standard-library leaves), `hashmap` its 2 closed terms (the crate is
generic in `T`: monomorphization is the next step of this phase). On curve25519-dalek,
947 of the 1,599 closed deep terms are printed: 24,000 lines of C, 2,135 functions and
prototypes, compiled by `clang -std=c11 -Wall` without a warning (the field arithmetic,
`pow2k` and its loop, the reductions, the scalar arithmetic, the global constants as
nullary functions). Of the rest, 472 are outside the fragment of the compiler, 17 have no
compiled code (a shallow leaf of theirs refers to a noncomputable function), and 163 are
refused by the printer: 157 use an opaque type it cannot lay out, `subtle::Choice` in 75
of them (among which the `conditional_assign`/`conditional_swap` of the field elements
whose borrows phase C recovered) and the iterator adapters (`Rev<Range<usize>>`,
`StepBy`, `Iter`) in the others, and 6 carry a closure in a value.

**What the C does not yet do.** Monomorphization of the generic functions (the printer
prints the closed terms; a call to `list_nth [U32]` gets a prototype and no body); a
table of C definitions for the external types of a crate (`subtle::Choice` is a `u8`),
the first blocker on dalek; recursive types (boxing); the `-loops-to-rec` loops are
recursive C functions (no tail-call promise); no memory management for vectors; the
warnings `clang -Wall` emits on the output (`-Wparentheses-equality`, unused temporaries)
are cosmetic and disabled by the harness scripts.

### P.2 Instances, external types, the first iterator primitive (2026-11-16)

**Instances.** The printer prints a generic function once per instance reachable from
the closed functions (and from the `entries` the user asks for): the type and
const-generic parameters (`Ty.var i`, `CArg.var i`) are resolved through the environment
of the instance, every descriptor the printer reads going through `resolve`, and the
instance is named after its arguments (`pair_swap__u32`). The worklist lives in Lean
(`CPrint.program`): the driver packages every deep term of the crate as an `AnyDeep` (the
generic ones instantiated with `Nat` and `0`, an interpretation the printer never reads)
and the call sites of a printed body (`crateFun`, from the `call` nodes) feed the
worklist. Checked by the harness: the generic `pair_swap` of the hand-written tests is
printed at `u32` for its closed caller.

**External types.** `externals := [(name, definition)]` on `#deep_c` gives the C
definitions of the opaque types of the closed world; `subtle::Choice` is
`struct subtle_Choice { uint8_t f0; };`.

**`Range<usize>::next`.** The first iterator primitive, `rangeNextUsize` in `Basic.lean`
(the `Iterator` impl of `Range` at the `Step` instance of `usize`, recognised by the
printer of the deep terms through `prim_required_impl`, with no type argument), rendered
by the C printer as the comparison of the bounds and the step of the start (the model
only fails on a `Step` invariant, impossible for `usize`). The `for i in a..b` loops of
dalek go through it.

**Numbers.** Compiler coverage on dalek: 1,234 of the 1,912 deep terms (1,144 after
phase C: the 122 `for` loops over ranges and their callers); the test suite is unchanged
(276 of 460, its loops are `while` loops). C: the `loops` crate prints 59 instances of
its 109 deep terms (the generic ones are now counted, and printed when reached) and the
harness still passes; dalek prints 1,112 function instances (947 before): 31,000 lines of
C compiled by `clang -std=c11 -Wall` without a warning, including the
`conditional_assign`/`conditional_swap` family on `subtle::Choice`, the `for` loops of the
field and scalar arithmetic (`add_assign`, `Scalar52::add`, `from_bytes`,
`from_montgomery`) and the global constants. The remaining refusals of the printer are
the iterator adapter types (`Rev<Range<usize>>` 36, `StepBy` 20, `RangeInclusive` 4,
`Iter`/`IterMut` 6) and 6 closures in values; 27 deep terms have no compiled code (a
noncomputable leaf) and are skipped by the driver.

**Next.** The adapters `Rev` and `StepBy` over ranges (the next iterator primitives,
which also need their types in the closed world as structures over a `Range`), the
`Array` literals (59 terms), `Into::into` and the `subtle` trait methods.

### P.3 The iterator adapters over ranges (2026-11-17)

The next blockers of the plan: `Rev<Range<usize>>` and `StepBy<Range<usize>>`, used by
the `for i in (a..b).rev()` and `step_by(k)` loops of dalek.

**Types.** `Rev` and `StepBy` become builtin types of the library (`BuiltinTy.rev`,
`.stepBy`), with the variants of their Lean models (`Rev I = { iter }`,
`StepBy I = { iter, step_by }`) and the constructor, projector and eliminator instances,
so that the C printer lays them out as structs over the range. The printer of the deep
terms refers to them (`builtin_type_refs`) without building or inspecting their values
(the deep terms only pass them through the primitives), as for `Vec`.

**Primitives.** Four primitives at `usize` (`rangeRevUsize`, `revRangeNextUsize`,
`rangeStepByUsize`, `stepByRangeNextUsize`), whose implementations are the
standard-library models at the `Step` instance of `usize` (`Iterator::rev` is
`Rev { iter }`, `Rev::next` is `next_back`, which steps the end down; `step_by` fails on a
zero step; `StepBy::next` is `next` followed by `step - 1` skips, hence the start advanced
by the step and bounded by the end). The C printer renders them accordingly. The printer
of the deep terms recognises the calls through a table of specifications
(`prim_required_impl`): the trait instances the call must be at (`IteratorRange
StepUsize`, the `DoubleEndedIterator` of `Range`), and, for the primitives at a single
instance, the instantiated signature it must have (as deep descriptors), which also
fixes the imprecision of `Range::next` (a `Range<u8>` would have matched).

**Checked** by the hand-written harness: the five range primitives as shallow one-liners
(`range_next`, `range_rev`, `rev_next`, `range_step_by`, `step_by_next`, whose `deep_eq`
are reflexivity) against values computed from the models (`rev_next (0..3)` is
`some 2, 0..2`; `step_by (0..10) 3` yields `0, 3, 6, 9` then `none`; `step_by 0` panics).

**Numbers.** On dalek all 36 `rev` and `Rev::next` sites and all 20 `step_by` and
`StepBy::next` sites are primitives now; the compiler covers 1,270 of the 1,912 deep
terms (1,234 before), and the C printer prints 1,204 function instances (1,112 before):
34,000 lines, `clang -std=c11 -Wall` warning-free, with the reversed-range loops of the
Pippenger multiscalar multiplication among them. The `step_by` loops (the `mul_base` of
the basepoint tables) are still outside the fragment, blocked by `LookupTable::select`,
a function with trait clauses: on dalek the `StepBy` rendering is exercised by the
harness only. The printer refuses 26 terms for an
opaque type (`RangeInclusive` 4, the slice iterators `Iter`/`IterMut` 22) and 6 for a
closure in a value; the compiler's largest remaining blockers are the `Array` literals
(59), `Into::into` (32), `into_iter`/`next` through trait clauses (about 80: the
`for x in slice` loops), the `subtle` methods (`conditional_negate` 22), `Ord::cmp` on
`i8` (20), `LookupTable::select` (18, a function with trait clauses), `Clone for [T; N]`
and `as_mut_slice` (17 each) and `@getTarget` (15).

**Next.** The `Array` literals (a node of the deep AST, with its compilation and the
proof case) and the slice iterators (`Iter<T>::next`, `iter()`, `into_iter` on slices and
arrays: a primitive over a slice and an index would cover the `for x in slice` loops).

### A.5 Array literals (2026-11-17)

The `Array` literals (59 terms on dalek, the constant tables of the field arithmetic and
the lookup tables; `copy_carray` in the tests) were leaves. They are a node of the deep
AST now: `array τ n h es` with `es : Exprs … (List.replicate n τ)`, denoting
`Env.toArray h (es.denote env)`, that is `Array.make n [e₁, …, eₙ]` exactly as the shallow
printer prints them (the `deep_eq` theorems stay reflexivity; the length proof of
`Array.make` is hidden inside `Env.toArray`, so that the correctness proof rewrites the
elements without a dependent-proof motive). The IR has the same node, the compiler maps
one to the other, the proof case is the one of `tuple`, and the C printer prints a
compound literal of the array struct. The printer of the deep terms finds the literals as
structure updates of the builtin array type (`StructUpdate` with `TBuiltin TArray`, the
elements by field index), which is how the pure AST represents array aggregates, not
as constructor applications (a first attempt matched `AdtCons` and never fired).

**Numbers.** All 59 array literals of dalek are nodes (100 in the deep file, counting
the four target configurations): the compiler covers 1,329 of the 1,912 deep terms
(1,270 before) and the C printer prints 1,263 function instances (1,204 before): 40,000
lines, `clang -std=c11 -Wall` warning-free, the constant tables of the field and scalar
arithmetic among them (nullary functions returning the array compound literal). The test
suite gains the two `copy_carray` constants (278 of 460), the loops harness exercises the
printed constant and no longer needs its stub, and the hand-written `arr_lit` is checked
by the harness.

**Next.** The slice iterators (`Iter<T>::next`, `iter()`, `into_iter` on slices and
arrays: about 25 concrete sites, plus the loops through trait clauses they would unblock),
`Into::into` (32), the `subtle` methods, `Clone for [T; N]` and `as_mut_slice` (17 each).

### A.6 The slice iterators (2026-11-17)

`slice::Iter<T>` becomes a builtin type of the library (`BuiltinTy.sliceIter`, the slice
and an index; the index of the Lean model is a `Nat`, described as a `usize` for the C
layout, which nothing in the verified part depends on since the deep terms never build or
inspect an iterator), with four primitives generic in the element type: `[T]::iter`,
`into_iter` on `&[T]` and on `&[T; N]`, and `Iter<T>::next` (the element at the index if
it is below the length, the index stepped). The C printer renders the iterator as the
slice view and the index; the printer of the deep terms maps the four standard-library
functions through `prim_table` (no trait instance to check). Checked by the hand-written
harness (`slice_iter`, `slice_into_iter`, `array_into_iter`, `slice_iter_next`: the
elements in order, then `none`). The test crates do not use slice iterators.

**Numbers.** On dalek the 30 slice-iterator sites (5 `iter`, 8 `into_iter`, 17 `next`)
are primitives; the compiler covers 1,341 of the 1,912 deep terms (1,329 before) and the
C printer prints 1,291 function instances (1,263 before): 41,000 lines,
`clang -std=c11 -Wall` warning-free. The printer refuses 16 terms (opaque
`RangeInclusive`, `IterMut`, the Rust `Result` and `CtOption` types, and 6 closures in
values). The compiler's remaining blockers are the calls through trait clauses
(`into_iter`/`next` of generic iterators, about 80, in functions outside the closed
world), `Into::into` (32), the `subtle` methods (`conditional_negate` 22), `Ord::cmp`
on `i8` (20), `LookupTable::select` (18), `as_mut_slice` and `Clone for [T; N]` (17 each)
and `@getTarget` (15).

**Next.** `Into::into` at concrete instances (`u64::from(u32)`-style conversions), the
Rust `Result` as a builtin type with variants (for the printer), `as_mut_slice` and
`Clone for [T; N]` as primitives (an identity and a copy), and the `subtle` methods on
`u64` as primitives of their models.

## 12. A complete example: modular inversion (2026-11-17)

`tests/src/modinv.rs` (the test crate `Modinv`) computes `a⁻¹ = a^(P-2) mod P` for the
prime `P` below `2^32` by square-and-multiply; everything is first-order checked
arithmetic, a `while` loop and calls. `tests/lean/Modinv/Example.lean` walks through the
pipeline: the generated deep terms and their reflexive `deep_eq` theorems, `#deep_report`
(the five functions and the constant compile), the end-to-end theorems
`inv_mod_ir_correct`/`pow_mod_ir_correct` (`compile_correct` composed with `deep_eq`: the
IR program computes the translated function), and the sample values by `native_decide`
(`3⁻¹ = 1431655764`, on the translated function and on the IR interpreter).
`Modinv/GenC.lean` prints the C (six functions, 130 lines: the constant as a nullary
function, `mul_mod` with its overflow and division checks, the loop body returning the
`ControlFlow` union, the loop threading its tuple state), and `Modinv/C/run.sh` compiles
it with `Modinv/C/harness.c` and checks the same values, the inverses of `2` and
`123456789`, `pow_mod 2 10`, `inv_mod 0`, and the overflow of `mul_mod` on operands above
`P`, which the C reports as the model does.

### C.2 The mutable slice of an array (2026-12-04)

`as_mut_slice` (17 sites on dalek, the serialisation of field elements and scalars) is
the last borrow idiom: `let (s, back) ← lift (Array.to_slice_mut a); …; back s'`, the
backward function writing the slice back into the array (`Array.from_slice`). It is a
fourth kind of `borrow` (`MutIndex.arraySlice`): the printer of the deep terms absorbs the
`lift` into a single primitive `arrayToSliceMut` whose implementation is
`lift (Array.to_slice_mut a)`, the compiler recognises its `bind` as it does for
`index_mut`, and the lemma `MutIndex.borrow_eq` is reflexivity for it (`lift x` is
`ok x`, and `to_slice_mut` is the pair of `to_slice` and `from_slice`). The C printer
renders the borrow as a slice view into a copy of the array and the application of the
backward function as the copy of the slice back into (a copy of) the array (`memmove`).
Checked by the hand-written harness (`arr_slice_set`).

**Numbers.** The 17 `as_mut_slice` sites of dalek (28 occurrences over the target
configurations) are borrows now; with the `i8` comparison below the compiler covers 1,347
of the 1,912 deep terms (1,341 before). The gain is small because the functions using
them (the serialisations `to_bytes`/`as_bytes`, the non-adjacent forms) also call the
`subtle` conversions and methods, which stay leaves: none of them reaches the C printer
yet (1,291 instances, unchanged), so on dalek these two renderings are exercised by the
harness only.

### A.7 `Ord::cmp` on `i8` (2026-12-04)

`core::cmp::impls::{impl Ord for i8}::cmp` (20 sites on dalek, the non-adjacent form of
the scalars) is a pure primitive `cmpI8` returning the builtin `Ordering`; the C printer
renders it as the two comparisons selecting the variant. Checked by the harness
(`cmp_i8`: `lt`, `eq`, `gt`) and by kernel evaluation of the IR. A parametric primitive
over the scalar types would cover the other widths when they appear.

**Numbers.** All 20 sites (36 occurrences) are primitives; see C.2 for the coverage,
shared with the mutable slice.

**Next.** The `subtle` conversions and methods are the blocker of the serialisation and
constant-time code of dalek: `Choice::from(u8)`, `bool::from(Choice)` (`Into::into`, 32),
`conditional_negate` (22), `ct_eq`; their models live in the dalek fork (external
contracts), not in the library, so they need either a table of user-provided primitives
(as `externals` provides types) or a model in the library. Then `Clone for [T; N]` at
concrete element types (17), `LookupTable::select` (functions with trait clauses, 34).

### P.4 The unchecked printer and the unchecked semantics of the IR (2026-12-07)

The printer no longer renders the checks of the model: no overflow checks, no bounds
checks, no error codes, no out-parameters. The reasoning: the contract of the printer only
needs to cover the runs on which the model returns a value (the specifications users
prove are of that shape), the checks and the error plumbing were a third of the primitive
table and most of the calling convention, and a second printer mode would have doubled
the trusted surface instead of shrinking it. So there is one printer, unchecked, and the
reasoning that dropping the checks is sound lives in Lean:

- `Aeneas/Deep/Unchecked.lean`: `Ty.value` (the value type of a statement, `τ` for
  `Result τ`), `Ty.toValue`/`Ty.ofValue`, `ScalarBinop.denoteU` (`+ - *` wrap, the others
  through `Option.ofResult`; `denoteU_of_denote` from the library's `*_equiv` lemmas and
  the bit-vector field), `loopU` (a `partial_fixpoint` in `Option`), `Stmt.execU` (the
  clauses of `exec` with the checks removed, into `Option`) and the theorem
  `Stmt.execU_of_exec : Ty.toValue (s.exec env) = some v → s.execU env = some v`, by the
  same strong induction on `sizeOf` as `compile_correct`. The loop case is
  `loopU_of_loop`, a fixpoint induction on `Std.loop` (`Std.loop.fixpoint_induct`) whose
  admissibility comes from the chain lemma `ITree.csup_ret_mem` (wrapped as
  `Result.csup_ok_mem` in `Primitives.lean`, where `Result` is transparent) and needs
  `import all Init.Internal.Order.Basic` (`admissible` is not exposed). The `switch` case
  needs a law about the eliminators: `ElimFn.elim_map` (naturality in the result type,
  `elim x (Alts.map f alts) = f (elim x alts)`), a new field of the class with the default
  proof `cases x <;> rfl`, which every generated instance gets (the OCaml now prints the
  instances as structure instances, `{ elim := … }`, since the anonymous constructor does
  not fill defaults; the eight test crates with eliminators and the dalek fork were
  regenerated). Naturality alone gives the pointwise relation of the alternatives under
  the two semantics by instantiating the result type at `Prop` (`elim_rel`).
- `Compile.compile_execU` (in `CompileCorrect.lean`): `compile e = ok s → e.denote env =
  ok v → s.execU env = some v`.
- `IR.lean`: `letStmt` carries `hα : α.isResult = false` (the compiler supplies it; a
  `let` of a `Result` value computed by a statement is `effectInExpr`), so that `execU`
  binds plain values; `Ty.isResult` moved to `Basic.lean`.
- `CPrint.lean`: `Dest` is `ret | declare | assign | discard` (a declaration settled to an
  assignment before `if`/`switch`/`loop`); functions return their value (`cType τ.value`);
  calls and globals are expressions; `scalarBinop` prints `uncheckedOp` (`(T)((U)a + (U)b)`,
  the arithmetic done in the unsigned type of the width so that the C has no signed
  overflow, which is undefined behaviour); `neg` is `(T)(-(U)a)`; `assert` prints nothing;
  `fail` prints `abort()`; the accesses have no bounds check; `realloc` failure aborts;
  the error enum and `errCode` are gone. The header of the file states the contract.
- The harnesses check the runs on which the model returns a value only (the error-code
  checks were dropped; `Tests.lean` asserts the model's overflow and the wrapping of
  `execU` on the Lean side).

**Numbers.** Hand-written harness: 35 checks pass. Loops harness: 9. Modinv: 8 (plus the
end-to-end theorem `inv_mod_c_correct` in `Modinv/Example.lean`). Dalek (fork regenerated with the new instances, rebuilt in 3.5 min): the compiler covers
1,347 of the 1,912 deep terms as before, the printer prints the same 1,291 instances, and
the C shrinks from 41,000 to 22,500 lines (no error plumbing); clang compiles it with
`-Wall` without a warning.
The proof side: `Unchecked.lean` is about 400 lines; `CPrint.lean` lost 80 lines.

**Design rule for Rust authors.** A panic is a bug the proof excludes; input validation
returns a value (`Option`, `Result`), which compiles as an ordinary ADT.

**Next.** A liveness or ownership argument for the in-place updates (the one remaining
informal step of the printer), the `subtle` primitives, Rust's `Result` as a builtin type.

### M.0 The ownership discipline of the views (2026-12-07)

`Aeneas/Deep/Own.lean`: `Own.check oracle resolve s`, a conservative alias analysis over
the A-normal form of the IR. Every variable whose type may hold a view or an array gets
the set of *roots* (buffers) its value may alias: a fresh root for a parameter, an
allocation (`vecNew`, an array literal, `arrayRepeat`, the copy of `arrayUpdate`) or a
local array, the roots of the sources for a view built from them (`arrayToSlice`, the
iterators, a projection, a call), their union for a tuple or a constructor. A store
(`appVar` of the backward function of a borrow on a slice or a vector, `sliceUpdate`,
`vecPush`, a call to a function storing into that argument) kills every live variable
aliasing its roots for the rest of the body, including the backward functions of other
borrows on them; a read of a killed variable is `useAfterStore`, a read inside the storing
expression after the store `readInStore`. A loop body is analysed to a fixpoint of the
roots of its `continue_` values, then once more with the variables it stores into killed
from the start, since it re-executes. A view of a local array flowing out of the function
is `escape`; an element which is itself a container is `nested` (phase M.5). The result
of a successful check is the list of the parameters the body may store into; the printer
computes it as a crate-wide fixpoint over the generic bodies (`CPrint.ownOracle`, type
variables treated as views, functions without a deep term assumed to store into every
argument) and runs the check at every instance it prints, with the types resolved; a
refused body is reported (`ownership: …`, counted in `Report.ownRefused`).

**Results.** Hand-written terms: 29 of 31 instances printed, one refusal, and it is a
real bug of the printer that the discipline caught: `array_into_iter` returned
`{a.data, n}`, a view of its array *parameter*, i.e. a pointer to a local; its harness
check is gone. (A first version also refused `as_mut_slice` as `nested`, since the
"element" of that borrow is the slice itself; fixed.) Loops crate: 60 of 77 printed, no
refusal; Modinv: no refusal; the harnesses pass (34, 9, 8 checks). Dalek: 1,282 of the 1,582 instances printed (1,291 before), 9 refusals, all of the same
kind: loop functions whose body is not compiled (`subtle` leaves, range indexing), for
which the oracle assumes the body stores into every argument and the loop then reads a
killed argument on its next iteration; those loops could not be linked anyway. The C
(22,350 lines) compiles with `-Wall` without a warning. Two refinements were needed to get
there, both sound by construction of the translation: the arrays a value holds are its own
storage (copied on assignment), so a callee can not store into them and they are kept
apart from the view roots (`Roots.storage`, which only the `escape` check ignores); and a
callee whose output type holds no view stores into no argument, since the translation
returns every container a function stores into (the output-type rule at the call).

**What this changes in the trust story.** The paragraph "the realisation assumes, as
Rust does, that the old value is dead" is gone from the printer's header: the property
is checked. What remains informal is that the discipline *suffices* for the in-place
rendering to be faithful, which is the simulation of phase M.3 (or its con-agua variant).

### L.0 The ground of phase L (2026-12-07)

- **The instance laws.** `CtorFn` and `ProjFn` now take the eliminator as a class parameter
  (`[ElimFn N T]`) and carry a law each, with a default proof: the β-law
  `elim_ctor : Fn.map (fun x => elim ρ x alts) (ctor ρ) = Alts.getV ρ (variants T) v h alts`
  (the constructor post-composed with the eliminator is the alternative of its variant; as
  curried functions, so that `rfl` proves it by η without destructuring the fields), and
  `proj_elim : proj ρ x = elim ρ x (Alts.structAlt ρ (variants T) h f)` (`cases x <;> rfl`).
  Both selectors take the bound they need (`v < variants.length`, `variants.length = 1`) so
  that they are total. The `ctor` and `proj` nodes of the deep AST and of the IR carry the
  `ElimFn` instance too (one more bound instance in every pattern), and the generated
  instances are structure instances in the order eliminator, constructors, projectors (the
  OCaml `print_instance ~field`), so that the defaults apply: every crate regenerated.
- **Fuel monotonicity.** `Aeneas/Deep/L/FuelMono.lean`, adapted from con-agua's
  (`L.exec_le : n ≤ n' → KExt (exec p n) (exec p n')`): the only change is the import of
  the vendored semantics instead of their program logic, which brought `Std.WP`.
- **The round trip of the text form.** Not a lemma: a check. `Aeneas/Deep/Tests/L.lean`
  serialises the program parsed from the printer's output and parses it again
  (`serProg (parse (serProg p)) = serProg p`), and `#deep_l` will do the same on every
  program it writes once `compileL` produces the AST (L.1): the text is then checked per
  program by evaluation, which is what a theorem would give, at no cost.
- **Results.** Everything regenerated and rebuilt, nothing changed: the three C harnesses
  pass (34, 9, 8), `Tests/L.lean` passes (13 checks), the eight test crates with instances
  differ only in the order and syntax of their instance lines, and dalek is at the same
  numbers (1,381 of 1,949 deep terms compile, 1,282 of 1,582 instances printed, 9 ownership
  refusals, 22,350 lines of C, clang clean). The default proofs of the two new laws went
  through on every generated type of the test suite and of dalek (about 3.5 minutes for
  the fork's deep module, as before).

### L.1 The compiler to the AST of L (2026-12-07)

`Aeneas/Deep/CompileL.lean`: `compileFn resolve resolveC s : Except String (L.FunDecl × instances)`
and `compileCrate fns : Outcome` (the program, the failures, the recursive instances), a
pure function with an explicit state (the next free local, the instances called, the
resolvers of the type variables at the instance) threaded through `Except`, no monad
transformer: the shape the proofs of L.2 and L.3 want. It makes the choices of the pilot
printer (the slot encoding of values, the masking and sign extension of narrow scalars, the
arithmetic shift, the calls of `__udiv64`/`__urem64`, which are now `FunDecl`s of the
module, hoisted calls, `while true` loops with `brk`) and adds what the text printer lacked:
the instances of generic functions, compiled at the arguments of their call sites through a
worklist as the C printer does, and the call graph, whose cycles name the recursive
instances the theorem of L.3 excludes (`i32_id` on the hand-written terms). `LPrint.lean`
is now the serialisation of the compiler's output (`serProg`) with the round-trip check per
program (`roundTrip`: the text parsed back serialises to the same text; a failure is
reported in the file). `Tests/L.lean` compiles the hand-written terms with `compileFn` and
runs them with the vendored `L.run` (13 checks) and checks the round trip.

**Results.** The 22 checks of the pilot's interpreter battery pass through the compiler
(modinv, the hand-written terms, the loops crate); the hand-written crate prints 15 of 31
functions (14 before: the instance `pair_swap__u32` is reached now); `e2e-l asm` compiles
modinv's program as before. Artifacts refreshed in `build/examples/conagua-pilot/`.

### L.2 The expression theorem (2026-12-07)

The word representation of the values of the IR and the theorem for the pure expressions
of the scalar fragment, in two new modules, `Aeneas/Deep/CompileLScalars.lean` and
`Aeneas/Deep/CompileLCorrect.lean` (≈ 2,300 lines, no `sorry`).

**The eliminator table.** A representation of the values of an *arbitrary* ADT of the crate
needs its eliminator without a per-node instance: `TypeNames` gains `elim? : (n : N) →
(ρ : TyEnv) → Option (Elim (denote n ρ) ((variants n).map (Tys.denoteD denote ρ)))`
(`none` for the opaque types) with two laws with default proofs, `elim_some` (an entry
exactly for the types with variants) and `elim_map` (naturality, as `ElimFn.elim_map`);
`ElimFn` gains `elim_canon` (the instance is the table's entry, by reflexivity). Typing
the table inside the class needs the denotation of the descriptors over an explicit
interpretation of the names, `Ty.denoteD D σ τ`; `Ty.denote σ τ` is now the reducible alias
`Ty.denoteD TypeNames.denote σ τ` (nothing in the repository unfolded `Ty.denote` by
tactic, so the refactor was invisible). `TypeRef.elim?`/`representable` dispatch to the
builtin types (`Vec` and the slice iterator have no entry). The OCaml emits the `elim?`
block of the `TypeNames` instance (the same `casesOn` lambdas as the `ElimFn` instances,
`none` for the types whose fields are not described), `deriving Repr, DecidableEq` on
`TypeName` (the compiler compares descriptors), and drops the instances of empty
enumerations (no constructor, `elim?` would contradict `elim_some`). All crates
regenerated; `tests/lean` builds (4,044 jobs).

**The compiler, total.** `CompileL.lean` has no `partial def` left in the theorem's path:
`expr`/`exprs`/`cond`/`condW` are structural (the helpers `two`/`one`/`call`/`cmpVals`/
`cmpW` take computed values, `condW` enumerates the comparisons), `stmt`/`branches` and
`bindPat` too; `subst` is structural (`substs` on lists; a parameter past the arguments
is `.unit`/`.lit 0`, as `tyAt`/`CArg.denote` denote it). The slot count became a
**layout** (`Layout`: `word`, `tuple`, `adt tagged vs`, `cf`), computed once per type by
`layoutF` (fuel on the nesting of ADTs, `mapE` instead of `mapM` for the proofs) and read
by `ctor`/`proj`/`switch` (`adtLayout`, `variantOffset`, `ctorVals`): the fuel mismatch of
L.1 (`slotsF 8` vs `7`) is gone. The compiler **checks the descriptors** where the IR only
states that denotations are equal (`Ty.beq`, soundness `Ty.eq_of_beq`): the fields of a
`ctor`, the field of a `proj`, the inputs/output of a `call` (`checkSig`), the shape of a
`switch`, a global's type; a `Result` type has no layout (a statement of that type yields
the words of its value, `Ty.value`); 128-bit scalars are refused everywhere (literals,
casts, comparisons). The constructor case is a pure function (`ctorVals`), not a loop.

**The representation.** `WEnv` = a type environment with the words of its type
parameters (`words : (i : Nat) → Layout → tyAt types i → List Word`); `WEnv.inst W targs
cargs f` instantiates it (the words of the `i`-th parameter are `f` on the `i`-th
argument, `wordsAt`); `words W l τ x` is defined by well-founded recursion on the layout
(with `wordsTuple`, `wordsFields`, `alts`), the ADT case going through `elimWords` (the
table's entry on alternatives returning the tag, zeros for the other variants and the
fields' words); the environment of the fields computes the words of the arguments at the
layouts below the ADT's (`if sizeOf l' < sizeOf vs then words W l' t y else []`), which is
what makes the recursion well-founded. `words` is `noncomputable` (the bound is `sizeOf`).

**The lemmas.** `words_agree` (two environments with the same types agreeing on the words
of the parameters agree everywhere; recursive theorems mirroring the definition);
`words_subst` (the words at an instance are the words of the substituted descriptor at the
base, `subst_aux` by induction on the size of the layout, with `denote_subst`/
`argEnv_subst`/`consts_subst` and the heterogeneous-equality toolkit `heq_fst/snd/cont/
done/hcons`, `elimWords_congr`, `alts_heq`); `words_length` (the words have the size of
the layout the compiler computed, `layoutF_mono` and the naturality of the table through
`alts_map_length`); the layouts' inversion lemmas; `subst_subst`; `getV_alts`,
`Fn.apply_curry/map`, `elim_apply_ctor` (the β-law applied), `alts_all_single` and
`proj_words_single` (the projection through `elim_rel`, the pointwise relation of the
alternatives of `Unchecked.lean`). Scalars (`CompileLScalars.lean`): the pure expressions
of L (`pureE`, `pval`, `evalE_pure`: a load-free expression evaluates to a function of the
locals), `scalarWord` (zero-/sign-extension to 64 bits), `normW` (the compiler's mask/sign
extension), the bit-vector lemmas for the widths 8/16/32/64 by `bv_decide` (and/or/xor/not,
add/sub/mul/neg, the 16 cast combinations, injectivity, the four comparisons, `usize` on a
64-bit platform: hypothesis `hplat : System.Platform.numBits = 64`), the literals
(`Int.bmod_eq_of_le` for the signed ones), booleans and characters.

**The theorem.** `expr_correct` (`CompileLCorrect.lean`): for an IR typed at the
environment of an instance (`WEnv.instW W₀ R C`, the compiler resolving by `subst R C`),
a *simple* expression (`IExpr.simple`: no conditional, call, global, closure, array; they
hoist statements) whose comparisons are at scalars, booleans or characters with the
standard instances (`IExpr.std`: `CmpTy`, `StdBEq`, `StdLT`, `StdLE`), if `expr st ctx e =
.ok v` and the type's layout is `l`, then `v.stmts = []`, `v.st = st`, the values are pure
and `v.vals.map (pval loc) = words W l τ (e.denote env)` whenever the locals hold the
words of the environment (`CtxRel`). Proved by induction on the size of the expression
(`expr_correct_aux`, the statements `ExprP`/`ExprsP`/`CondP`/`CondWP`), one case per
node: the constructor case is the β-law + `getV_alts` + the double substitution of the
fields (`wordsFields_ctor`, `layoutsAt_of_checked`), the projection case the projection
law + `wordsFields_drop_take` (the field is a slice of the fields' words, by `words_length`).

**Results.** Dalek: C unchanged (1,381/1,949 compile, 1,282/1,582 printed, 9 ownership
refusals, 22,351 lines, clang clean); L: 19/1,582 instances in the scalar fragment (1,082
need arrays, L.4; 127 unrepresentable ADTs; the descriptor checks refuse 48: 26 "the
descriptors differ" on a `Result` output of a `Stmt.call`, 22 "the numbers of descriptors
differ", to look at with the calls in L.3). The pipeline now runs `#deep_l`
(`build/dalek-trial/pipeline-L2.sh`, `GenDalekL.lean`, output `l/dalek.l`). Tests: the 13 L
guards and the round trip, all crates, the C harnesses unchanged.

**Lessons.** A class field whose type mentions a sibling needs the sibling's dependencies
defined before the class (hence `denoteD`); `Option (Elim …)` is `Type 1` and `some (elim ρ)`
instantiates the implicit `{τ}` (state the laws with `Option.get`/explicit lambdas); a
local variable of class type is a *local instance*: `x < y` in a definition with `(ord : LT
…)` in scope resolves to `ord`, so `StdLT` is stated on `.val`; structural and
well-founded recursion of theorems over the IR fail once a case uses `cases` on a
parameter in tactic mode (the measure keeps the original variable) → the usual
strong induction on `sizeOf` with explicit `ExprP n`; `rw` cannot see through `WEnv.env
(W.inst …) = Ty.argEnv W.env …` (reducible but not syntactic: give the environment
explicitly and use `erw`); `generalize` cannot abstract `TypeRef.variants T` (the type of
the instance's `elim` mentions it) → relate alternatives pointwise with `elim_rel`
instead; the `▸` of the IR is `Eq.rec`-shaped in one node and not in another
(`eqRec_heq` vs a lemma stated with `▸`); `simp` does not rewrite in implicit arguments
(the shape of `Alts`): name them (`(shape := [Δ])`); `rcases … with rfl` and `subst h`
eliminate the variable the user does not expect (use `subst x`); `cases … with | ctor a b`
names only the explicit fields (`rename_i` for the implicit and instance ones). `sizeOf`
is not executable: a definition bounded by it is `noncomputable`.

**Next.** L.3: the statement theorem (locals, `letVal`/`letStmt`, `ite`, `switch` with
the pointwise relation, loops by `loopU.partial_correctness`, the calls with the callee
hypotheses) and the crate theorem; look at the 48 descriptor refusals on dalek.

### L.3 The statement theorem and the crate theorem (2026-12-08)

The expression theorem generalised to the expressions which hoist statements, the
statement theorem (locals, bindings, conditionals, `switch`, loops, calls, the checked
scalar operations), the function theorem through `L.run` and the crate theorem over a
dependency order, in five new modules (≈ 4,800 lines, no `sorry`):
`Aeneas/Deep/CompileLRun.lean` (runs of the compiled statements), `CompileLExpr.lean`
(the expression theorem, moved out of `CompileLCorrect.lean`, which keeps the
representation and its lemmas), `CompileLOps.lean` (the words of the checked
operations), `CompileLStmt.lean` (the statement theorem), `CompileLCrate.lean` (the
function and crate theorems).

**Runs (`CompileLRun.lean`).** `RunsTo p ss s₀ sig s₁ := ∃ n, (exec p n (seqOf ss)).run s₀
= .ok (sig, s₁)` (fuel is existential; the composition lemmas `RunsTo.cons/append/
cons_exit/append_exit` combine fuels through con-agua's `exec_le`); `Frame n s₀ s₁` (the
memory unchanged, the locals below `n` unchanged); `readsIn ctx lo hi e` (an expression
reads only the locals of the context or the fresh range `[lo, hi)`, so that a hoisted
value survives the statements hoisted after it, `pval_frame`); the statements the
compiler emits (`exec_set/ret/ite/abort/call`, `RunsTo.sets`: distinct locals set to pure
values which do not read them). `callFn_of/ok`, `lookupFn_of/ok`, `invoke_of_run` connect
`L.run` (a callee specification stated on `run`) to the caller's state.

**The expression theorem, general (`CompileLExpr.lean`).** `IExpr.simple` is gone:
`ExprRes W₀ R C prog st ctx v ws` states that the state grew (`StOK`), the values are pure
and read the context or the fresh locals, and from any state related to the environment
(`CtxRel`, the type binder now explicit) the hoisted statements run (`Frame st.next`) and
the values evaluate to `ws env`. The induction is over all states (the hypotheses
`st.resolve = subst R C`, `st.resolveC = substCArg C`, `CtxBelow ctx st.next` inside the
statement); the L.2 cases port through four combinators (`ExprRes.pure/congr/map/seq2`,
`CondRes.of1/of2/map`), and the new cases are `ite` (`ExprRes.ite`: the branch taken
stores its value in fresh locals, `RunsTo.ite_true/false`), `call` of a crate function
and `global` (`ExprRes.call`: the callee by its specification `CalleeOK`, then
`setLocs`). The callees are a predicate on the IR, `IExpr.callees W₀ R C prog`: at every
pure call site the program's function named `instName R C base targs cargs` computes, on
the words of any arguments, the words of the model `callImpl` (the implementation of
the instance on the cast arguments, `IExpr.denote_call`); `IExpr.std` now descends into
`ite` and the calls.

**The statement theorem (`CompileLStmt.lean`).** The destinations: `DestRes prog st d ss s₀
ws` (returned with `.ret ws`; stored in the locals of `d`, the others below the state
unchanged; or discarded with a frame), `DestOK ctx st l d` (the locals of a destination
are distinct, as many as the layout's slots, below the state and outside the context),
`yield_ok`, `DestRes.after/mono/ite_true/ite_false`. `StmtRes st ctx d ss st' l val`:
whenever the unchecked semantics returns (`val env = some v`), the statements run to the
destination with `words W l τ.value v`. The theorem `stmt_correct` (strong induction on
the size, `StmtP`/`BranchesP`) for `s.std`, `s.callees W₀ R C prog` (a fallible call:
`CalleeOKR` on the runs of the model which return, `callImplR`; a global: `globalImplR`)
and `DivOK prog` (the division routines compute `a / b` and `a % b` on a non-zero
divisor, assumed in L.3). The cases: `pure` (the compiler now refuses a pure expression
in `Result`, which has no layout), `ret`, `letVal` (the compiler now computes the layout
of the bound value: its variables are related to their locals, `bindPat_ctx`, by the
mutual recursor of `Pat`/`Pats`, with `CtxRel_cons/append/fields`), `letStmt`/`bindStmt`
(the inner statement to fresh locals), `call` (`.crate` through `ExprRes.callR`; `lift`
passes its argument through: the abstract `lift_model` eliminates the casts by `subst`),
`global`, `scalarBinop` (the checked operations: `scalarWord_sub/mul/shl/shr_u/shr_i/
div/rem`, the compiler now checks the width of the shift amount's type too) and `neg`
(`scalarWord_neg`: `IScalar.neg` had to be `@[expose]`d), `assert`, `ite`, `switch`
(the layout is computed before the scrutinee; `checkShape` now also bounds the number
of variants by `2^64`, the tags being words; the dispatch is a chain of `ite` on the tag,
`BranchesP`: the `k`-th branch runs when the tag is `i + k` and its field locals hold the
fields; the relation of the words of the scrutinee to the branch taken is the naturality
of the eliminator, `elim_rel` with `alts_rel_gen`: a generic lemma over lists of types,
where `subst` eliminates the cast of the shape, and `Alts.get`/`get_getV`/`apply_heq` to
reach `getV_alts`), `loop` (`loop_run` by `loopU.partial_correctness` with a motive over
L states: the loop locals hold the words of the state, one iteration is the body, the
tag test, the update `sets` or the exit `yield … ++ [brk]`, `DestRes.while_cont_iter/
while_done` on con-agua's `while` through `exec_while_cont/brk/ret`; the compiler now
computes the layouts of the state and of the result before the initial expression, and
the update is a `sets`). Parameters of unrepresentable types are fine: `CtxRel` is
conditional on the layout, and every use of a variable requires it.

**The function and crate theorems (`CompileLCrate.lean`).** `compileFn` builds the
context of the parameters as slices of the first locals (`paramCtx` with `fieldLocals`,
the same lists as before): `fn_correct` composes `compile_correct` (the checked
semantics of the IR is the denotation of the term), `Stmt.execU_of_exec_ok`,
`stmt_correct` with the frame `Locals.init` holding the words of the arguments
(`CtxRel_fields`, `range_map_init`) and `callFn_of`/`lookupFn_of` into `CalleeOKR W₀ R C
prog name (fun xs => e.denote xs)`. `crate_correct`: for instances (`Inst`: name,
arguments, signature, term at `W₀.instW R C`) listed in an order where the callees of
each precede it and compiled into the program (`InstOK`), every instance is correct,
provided the callees of each follow from the theorems of the earlier ones (`hcal`, which
the user discharges with the denotation theorems of the crate: the model of a call site
is the denotation of the instance called).

**Lessons.** A section variable `(R C)` makes `StOK.res R C h hres`: declare such
helpers with their own implicits. `cases h` on `ok (a, st₂) = ok (ss, st')` substitutes
`st₂` away: refer to `st'` after. `obtain ⟨rfl, _⟩ := he` with `he : tagged = decide …`
eliminates the name: keep the equation. `words` on `.cf` yields `(0 :: ws) ++ zeros`
(`List.cons_append` before `List.cons.injEq`). `omega` does not see through a lambda
application `(fun env => …) env` nor an unreduced projection: `beta_reduce`/`show`
first. `bv_decide` needs the shift bound as `t.ult (ofNat w) = true`, not `t.toNat < w`;
unsigned division is too heavy for it at 32 bits (`toNat` reasoning instead). A
`▸` whose expected type reduces (`Alts (l :: L) B` to a product) fails: state the lemma
over variables and `subst`. The `induction` of a subst-ed variable renames the
generalised hypotheses in context order.

**Validation.** `lake build Aeneas.Deep` (3,439 jobs, the 13 guards of `Tests/L.lean`
pass); `tests/lean` builds; dalek (`pipeline-L2.sh`, unchanged results): C
1,381/1,949 terms compile and 1,282/1,582 instances print (22,351 lines, clang-clean,
9 ownership refusals); L 19/1,582 closed functions (1,090 need arrays, 127 unrepresentable
ADTs, 48 descriptor refusals: 26 "the descriptors differ" on the `Result` output of a
`Stmt.call` and 22 on the number of descriptors). The 48 are the 26 `Default::default`
instances and the field constants of both backends, whose bodies call functions of
the crate: on dalek the crate tables are noncomputable, the driver casts the terms to
dummy `FunNames`/`GlobalNames` instances (see P.2), and `checkSig` compares the call
nodes' descriptors with the dummy signatures (`unit`). The C printer reads the
signatures from the call nodes; the L compiler cannot (the theorem needs the callee's
own layouts). The driver (`CDriver.packageDeepTerms`) now uses the crate's own
`FunNames`/`GlobalNames` instances when they are computable and the dummies otherwise,
so a crate with computable tables goes through: the modular inversion example
(`tests/lean/Modinv/GenL.lean`, `build/examples/modinv.l`) compiles 6/6 functions to L
(`inv_mod`, `mul_mod`, `pow_mod`, the loop and its body, the constant `P`), and the
vendored interpreter on `inv_mod` of 3, 5, 7, 123456789 and 4294967290 returns the
values of the Lean model. `Modinv/Example.lean` (section 5) instantiates `fn_correct` on
`inv_mod` (`inv_mod_l_correct`): under `DivOK`, `std` and `callees`, if `inv_mod a = ok v`
then some fuel runs the L function `inv_mod` on the word of `a` to the word of `v`, memory
unchanged; the layouts are discharged by `rfl`. Dalek's tables stay noncomputable, so its
48 remain.

**Next.** L.4: the arena with value semantics (arrays and slices, dalek's field
arithmetic); prove `DivOK` for `udiv`/`urem` (long division loops); automate `hcal`
(the call sites' models from the denotation theorems and the resolved instance names);
recursion (L.5).

### L.4 The arena (2026-12-09)

**Design, as implemented.** One word array `HEAP` (`ArrId 0`) and one global `TOP`
(`CompileL.lean`): a bump allocator `__alloc(n)` emitted with every program (locals: the
size, the offset; aborts with the code `OOM = 4` when `len64 HEAP - TOP < n`), blocks never
freed, **value semantics by copying**: `arrayUpdate`, `sliceUpdate`, `vecPush` and the
backward functions of the borrows allocate a fresh block, `copy64` the container's and
store the element; no block below `TOP` is ever written again, so the memory frame of a
run is an *extension* (`MemExt`: the same outside the arena, `TOP` grown, the words below
the old `TOP` unchanged) and the representation of a value is monotone under it. Layouts:
`.block elem n` for `[T; n]` (one word, the offset), `.slice elem` for a slice and for
`Vec<T>` (offset, length; no capacity: the model has none), `.setter container` for the
backward function of `index_mut` (the container's words then the index), `.back block`
for `Array.from_slice` (the array's words). The primitives of the fragment: `arrayIndex`,
`arrayUpdate`, `arrayRepeat`, `arrayToSlice`, `sliceIndex`, `sliceUpdate`, `sliceLen`,
`vecIndex`, `vecPush`, `vecLen`, `vecNew`, the borrows (`Stmt.borrow`, `IExpr.appVar`),
array literals, `rangeNextUsize`, `rangeRevUsize`, `revRangeNextUsize`, `cmpI8`; `stepBy`
and the slice iterators remain. A heap read is hoisted into a `set` of a fresh local
(`loadWords`) so that the values of expressions stay pure. `Aeneas/Deep/Tests/L.lean`
runs the container terms on an arena (`arena`, `runA`): `arr_get`, `arr_incr`,
`arr_lit`, `arr_slice_set`, `vec_set`, the exhausted arena, the range iterators, `cmp_i8`.

**The representation relation** (`CompileLCorrect.lean`, rewritten, 2,460 lines). `words`
(a function) became `Rep W m l τ x ws : Prop` (a relation indexed by the memory), with
`WEnv.rep` relational too. An ADT is represented through its **canonical form** (`Canon T ρ
x v hv fs`: every elimination of `x` applies the alternative `v` to `fs`), which a
constructed value has by the β-law (`Canon_ctor`), a `switch` computes with (`Canon_elim`)
and a projection selects a field of (`Canon_proj`); the naturality-based machinery
(`elimWords`, `alts`, `getV_alts`, `alts_rel_gen`) is gone. The closures are `HEq` to the
setter or `from_slice` of a container (the descriptor of the argument may differ from the
element's: the compiler checks they agree when it lays the closure out). Lemmas: the
clause equations (`Rep_scalar`, …, `Rep_back`; `simp only [Rep]` unfolds the inner
occurrences too, so proofs rewrite with them and close the impossible cases with
`rep_absurd`/`shape_absurd`), `Rep_mono` (extension), `Rep_agree`, `Rep_subst` (the
instance), `Rep_length`, `RepEnv`, `Rep_instW`, `CtxRel` on a state (`ArenaOK` and the
locals represent the environment in the state's memory). **Plainness**: `Rep_subst` is
false for a closure whose container is a type variable at the instance (no representation
there, one at the base), so the compiler checks `Ty.plainB` (the containers of closures
explicit) on every descriptor it relates across environments (`checkTy`, `paramCtx`, the
fields of an ADT in `layoutAt`) and the lemma assumes it. `layoutAt` restructured: the
vector in `layoutVec`, the closures in one clause.

**The runs (`CompileLRun.lean`).** `Frame n N s₀ s₁` (the memory extended, `MemExt`, by at
most `N` words, the locals below `n` unchanged; `Frame.trans` adds the bounds). `AllocOK
prog` (the routine `__alloc` is in the program: its specification is proved, `alloc_run`,
`exec_alloc`, not assumed). A write at or above the old `TOP` (`WriteAbove`) after an
allocation is an extension (`MemExt.of_writeAbove`). The block statements the compiler
emits: `exec_copyStore`/`exec_copyStoreG` (allocate, `copy64` the container, store the
element: the new block holds the container's words with the element's replaced),
`exec_loadWords` (the hoisted loads of an element, `heapWords`).

**The primitives (`CompileLPrim.lean`, new).** A primitive is applied in the IR at the
descriptors of the call site and implemented at the substituted descriptors of its
signature; `checkSig` makes the two resolve alike at the instance, and `Rep_transport`
(two plain descriptors with the same substitution represent a value by the same words)
crosses from one to the other. Then one representation lemma per primitive (`Rep_to_slice`,
`Rep_slice_len`, `Rep_vec_len`, `Rep_vec_new`, `Rep_repeat`, `Rep_ordering`, `Rep_set_array/
slice/vec`, `Rep_from_slice`, `Rep_vec_push`, the iterators `Rep_range_usize`,
`Rep_rev_range_usize`, `Rep_option_usize`) and the inversions of the models
(`array_index_ok`, `slice_update_ok`, `vec_push_ok`, `array_borrow_ok`, …: the model
returned, so the index was in bounds, and its value is the list operation).

**The expression theorem (`CompileLExpr.lean`).** `ExprRes` gains the arena: `∀ env, ∃ Nb, ∀
s₀, CtxRel → Nb ≤ free s₀.mem → ∃ s₁, RunsTo ∧ Frame st.next Nb s₀ s₁ ∧ …` (the bound
comes after the environment, before the state: it is the size of what the expression
allocates, which depends on the values but not on where they are), composed like fuel.
The new cases: the six pure primitives (`arrayToSlice`, `sliceLen`, `vecLen`, `vecNew`,
`arrayRepeat`, `cmpI8`; the others are statements, the compiler refuses them here), array
literals (`allocTo` + `storeWords`), `appVar` (the closures the borrows produce: the
backward function of `from_slice` returns its argument's block when the length agrees, the
setters of an array, a slice or a vector allocate, copy and store, `ExprRes.copyStore`).
`CalleeOK`/`CalleeOKR` quantify the bound likewise:

```
∀ xs v, Option.ofResult (impl xs) = some v → ∃ Nb, ∀ mem ws, ArenaOK mem →
  RepEnv (W₀.instW R C) mem ls inputs xs ws → Nb ≤ free mem →
  ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧ MemExt mem mem' ∧
    top mem' ≤ top mem + Nb ∧ Rep (W₀.instW R C) mem' l τ v ws'
```

**The statement theorem (`CompileLStmt.lean`, rewritten).** `DestRes prog st d ss s₀ Nb Q`
(the destination of the value, the memory extended by at most `Nb`, `Q` on the final
memory and the words), `StmtRes … val := StOK st st' ∧ ∀ env v, val env = some v → ∃ Nb, ∀
s₀, CtxRel → Nb ≤ free s₀.mem → DestRes … (Rep (W₀.instW R C) · l τ.value v)`. A value
stored in locals must be plain (the hypothesis `hdp` of `stmt_correct`): its
representation is then transported between the descriptors of the binder and of the
value. A loop sums the bounds of its iterations (the motive of
`loopU.partial_correctness` carries the bound of the rest of the loop). The new cases:
the statement primitives (`prim_case`: `arrayIndex`, `sliceIndex`, `vecIndex` hoist the
loads of the element, with no bound check: the model returned, so the index is in bounds,
which is all the total direction needs; `arrayUpdate`,
`sliceUpdate`, `vecPush` allocate and copy, `copyStoreV_run`; `rangeNextUsize`,
`rangeRevUsize`, `revRangeNextUsize` are word arithmetic), the borrows (`borrow_case`:
`Stmt.borrow` of an array, a slice, a vector or an array as a slice binds the element (or
the slice) and the closure, whose layout `.setter`/`.back` holds the container and the
index, so the closure's words are the container's: no allocation until the closure is
applied). The `switch` case now goes through the canonical form (`Canon_unique`: two
canonical forms of a value agree, by classical case analysis).

**The function and crate theorems (`CompileLCrate.lean`).** `fn_correct` and
`crate_correct` take `hW : W₀.mono` (the representation of the base's type parameters is
stable under extension: `closed_mono` for a closed crate) and `hal : AllocOK prog`;
`fn_correct` concludes `CalleeOKR W₀ R C prog name (fun xs => e.denote xs)` with the arena
bound. `Modinv/Example.lean` (section 5) instantiates it on `inv_mod` (`WEnv.closed`):

```
theorem inv_mod_l_correct … (hdiv : DivOK prog) (hal : AllocOK prog) … (a v : U64)
    (hv : inv_mod a = .ok v) :
    ∃ Nb, ∀ mem : L.Mem, ArenaOK mem → Nb ≤ free mem → ∃ n mem',
      L.run prog n "inv_mod" [UInt64.ofBitVec a.bv] mem = .ok ([UInt64.ofBitVec v.bv], mem') ∧
      MemExt mem mem'
```

**The compiler, changed by the proofs.** `checkSig` refuses a call whose type arguments
are not plain, and the calls (`IExpr.call`, `Stmt.call`, `Stmt.borrow`) compute the layouts
of their inputs (the callee's specification is stated on them); `letVal`, `letStmt`,
`bindStmt` refuse a bound type which is not plain, `loop` a state or a result which is not
plain (the values stored in locals cross descriptors); `appVar` dispatches on the layout
of the closure and refuses the others. `Stmt.callees`/`Stmt.std` recurse into the
arguments and the body of a borrow. 1,000,000 heartbeats for `expr_correct_aux` and
`stmt_correct_aux` (one theorem each, a case per node).

**Lessons.** `Result` is coinductive (an ITree): no `cases` on an equation between
results, `Result.ok.injEq`/`fail_not_ok`/`bind_ok`. A `?_` in `obtain … := term` is
dropped silently: `have` the facts first. `rw` with a clause equation fails when the
implicit descriptors were elaborated through `subst`: apply it as a function (`Eq.mp
(Rep_block … x) h`, `(Rep_range_usize … x w).mp`). `omega` treats two elaborations of the
same length as two atoms: bridge with `Nat.lt_of_lt_of_eq` or close by `rfl`. `simp only
[f]` on a definition by pattern matching unfolds to the match: state the equation for the
constructor at hand with `rfl`. `split at h` splits the first match it finds, perhaps an
inner one: `cases` the discriminant first. `HList` lives in `Type 1`: state uniqueness
over `Prop`-valued alternatives. A multi-line structure instance in `set … with` fails to
parse: one line. The bound before the state (and not after) is what makes the loop case
compose.

**Validation.** `lake build Aeneas.Deep` (3,441 jobs, no `sorry`; `#print axioms
crate_correct`: `propext`, `Classical.choice`, `Quot.sound` and the native axioms of the
`bv_decide` lemmas of L.3); the 31 guards of `Tests/L.lean`; `tests/lean` builds (4,058 jobs,
`Modinv` with `inv_mod_l_correct`); `Modinv/GenL.lean` still compiles 6/6 functions, the
same L as in L.3 plus the routine `__alloc`. Dalek (`build/dalek-trial/pipeline-L4.sh`): C unchanged (1,381/1,949
terms compile, 1,282/1,582 instances print, 22,351 lines, clang-clean, 9 ownership
refusals); L **131/1,582** instances (19 in L.3), none refused for its containers any
more. Of the 1,451 others, 1,070 stop at a call site whose descriptors differ from the
callee's signature: dalek's crate tables are noncomputable, so the driver hands the
compiler the dummy tables (P.2) whose signatures are `unit`, and `checkSig` refuses (the
same cause as the 48 of L.3, now reached by every function calling the crate: the field
arithmetic among them); 275 do not compile to the IR (the leaves: `Into::into`, `Clone`
for arrays, `subtle`, `from_fn`, closures), 85 use ADTs with no layout (`subtle::Choice`
and the types holding it), 15 use 128-bit scalars, 6 take closures as parameters. So the
next yardstick on dalek is computable crate tables (or tables of signatures alone,
computable even when the implementations are not), not the compiler.

**Next.** Computable signature tables for dalek (the 1,070); `DivOK` (the long-division
loops); `stepBy` and the slice iterators; automate
`hcal` (the call sites' models from the denotation theorems); L.5 (in-place stores under
the M.0 discipline, recursion, 128-bit scalars); L.6 (the driver with the theorem
instantiated, the x64 step).

### L.4b The signature tables of a noncomputable crate (2026-12-10)

**The problem.** Dalek's `FunNames`/`GlobalNames` instances are noncomputable (their
implementations refer to the axiomatized externals of `FunsExternal.lean`, and the
generated file is a `noncomputable section`), so the driver handed the compilers dummy
tables whose signatures are `unit`. The C printer does not mind (it reads the signatures
from the call nodes), but `checkSig` of the L compiler compares a call node with the
callee's signature, and refused every function calling the crate (1,070 in L.4).

**The fix (the driver only; nothing regenerated).** The signatures are data, the
implementations are not. `CDriver.sigFunNamesOf`/`sigGlobalNamesOf` read the signature of
every constructor of the name enumeration off the crate's instance by reduction (`whnfD`
of `FunNames.sig c`, `GlobalNames.ty c`: the projection of the arm; the implementation is
never unfolded) and build a computable table, a `casesOn` on the enumeration
(`enumTable`), wrapped in `CPrint.sigFunNames`/`sigGlobalNames` (unsafe stand-ins: those
signatures, and `unsafeCast ()` for the implementations, which neither printer
evaluates). The driver uses the crate's instance when it is computable, these tables
otherwise, and the dummies only if the reduction fails. The tables agree with the
instances by construction (they are their reducts); `Tests/L.lean` checks by evaluation
that they agree on the test crate (8 functions, with type variables and closures in the
signatures, and an empty table of globals), and that the dummies do not. The theorem is
unaffected: it is stated with the crate's instance, and the compiler reads only the
signatures.

Considered and rejected: a second, signature-only table emitted by `ExtractDeep.ml` (every
crate regenerated, ≈ 4,500 duplicated lines on dalek, agreement with the instance only by
the printer); arms of the instance through per-function signature constants (the same,
and a delta step in every `deep_eq`); `implemented_by` on the instance (a compiled
instance whose implementations lie, which `native_decide` would trust).

**Results.** Dalek (`build/dalek-trial/pipeline-L4b.sh`): L **1,149/1,582** instances (131
in L.4); C unchanged byte for byte (1,282/1,582, 22,351 lines, clang-clean); no descriptor
refusal left. The 433 others: 275 do not compile to the IR (the leaves: `Into::into` 32,
`Clone` for arrays 10, `zeroize` 8, `Ord::min` 8, `subtle` methods, closures 10, …), 85
use `subtle::Choice` (an opaque type: no layout), 37 use builtin types with no layout (29
slice iterators, 4 `RangeInclusive`, 2 `IterMut`, 2 `core::result::Result` as an ADT), 20
use 128-bit scalars, 10 `step_by`, 6 take closures as parameters. `Aeneas.Deep` and
`tests/lean` build; modinv's L is unchanged.

**Next.** The slice iterators and `step_by` (39 dalek functions); a layout for the opaque
types given by the user (as `externals` gives their C), for `subtle::Choice` (85); `DivOK`
(the long-division loops); automate `hcal`; L.5.

### L.4c The slice iterators (2026-12-10)

**The layout.** The model of `slice::Iter<T>` is the structure `{slice : Slice T, i : Nat}`,
not the ADT its descriptor describes (`[slice T, usize]`: the index is a `Nat`), so it has no
eliminator and the representation of ADTs does not apply. A new layout `.iter elem`, the
last constructor of `Layout` (the case analyses of the earlier proofs keep their order and
gain one case each): three words, the slice (offset, length) then the index. Its clause of
`Rep`: the words of the slice, the index as a word, and the index within the slice (`i ≤
length`: the model's iterators never pass the end, and the clause makes it an invariant, so
the index fits a word). `layoutAt` lays `Iter<T>` out with `layoutIter`; the inversion
`layoutAt_adt` is now three-way (vectors, slice iterators, the other ADTs; its twelve
users updated). `Rep_iter`, `Rep_iter_slice` (an iterator is its slice and its index), and the
new cases of `Rep_mono`, `Rep_agree`, `Rep_subst` (`iter_subst`), `Rep_length` and
`layoutAt_mono`.

**The primitives.** `sliceIter`, `sliceIntoIter`: the slice's words, then `0`;
`arrayIntoIter`: the array's offset, its length, `0`; `sliceIterNext`: if `i < len`, the
loads of the element (as `sliceIndex`), the tag `1` and the iterator at `i + 1`, otherwise
the tag `0`, zeros and the iterator unchanged (the loads stay in the branch: past the end,
the address may be past the arena). The proofs, in `prim_case`: the model's inversion
(`slice_iter_next_ok`), the representation of an option at any payload
(`Rep_option_none/some`, generalising `Rep_option_usize`), `Rep_slice_iter`,
`Rep_array_as_slice`, the `HEq` congruences of the four models; the payload of the option
is laid out with one level of fuel less than the iterator's elements, identified by
`layoutF_le`. `prim_case` now runs at 1,000,000 heartbeats (it was just under the
default, and every `rfl` on a layout now tests one more type).

**Lessons.** `a :: b ++ c` is `(a :: b) ++ c` (`::` binds tighter than `++`), and the
membership splits follow that shape. `L.Var` is `Nat`, but `omega` does not see through it:
`show` the goal at `Nat`, or wrap `omega` in `Nat` lemmas. `rfl` on `it' = x₁` eliminates the
variable on the right, possibly the one still in use: name the equation and `subst it'`. A
bound proved about a term elaborated elsewhere (`Slice.val` at another spelling of the
element type) does not rewrite: let unification produce it in place (`rw
[UInt64.toNat_ofNat_of_lt' (slice_length_lt hplat _)]`).

**Validation.** `Aeneas.Deep` builds, no `sorry`, the axioms unchanged; `Tests/L.lean` runs
the four primitives on an arena (six new guards: `next` in bounds, at the last element and
past the end). Dalek (`build/dalek-trial/pipeline-L4c.sh`): L
**1,177/1,582** instances (1,149 in L.4b; 28 of the 29 functions stopped by the slice
iterators compile, the last one now stops at a `core::result::Result` used as a value); C
unchanged byte for byte. The 405 others: 275 do not compile to the IR, 85 use
`subtle::Choice`, 20 use 128-bit scalars, 10 `step_by`, 9 builtin types with no layout (4
`RangeInclusive`, 3 `Result`, 2 `IterMut`), 6 take closures as parameters.
`tests/lean` builds (4,058 jobs); modinv still compiles 6/6 functions to L.

**Next.** `step_by` (10); a layout for the opaque types given by the user (85); `DivOK`;
automate `hcal`; L.5.

### L.4d Scalars wider than a word: generic limbs (2026-12-10)

**The representation.** A scalar of `64 n` bits is `n` words, the least significant first,
holding the two's complement of its value: a new layout `.limbs n` (the last constructor of
`Layout` again) and a clause of `Rep`: `ws = limbsOf n (scalarNat ty x)`, where `limbsOf n v`
is the `n` digits of `v` in base `2 ^ 64` and `scalarNat ty x` the natural number of the bit
vector. `layoutAt` lays `u128` and `i128` out as `.limbs 2`. The lemmas on `Rep` gain the
case, memory-independent like a word; `layoutAt_scalar` now takes the bound `bitsOf ty <
128` (its 27 users pass the one the compiler checked) and `layoutAt_scalar'` is the
two-way inversion.

**The operations** (`CompileL.lean`): each arm of the compiler on scalars is now `if wide ty
then <limbs> else <the word, unchanged>`, so the earlier proofs gain one split and keep
their body. The builders: `litL` (a literal), `addL` (the carry chain: the carry out of `a
+ b + c` is `(a + b <u a) | (a + b + c <u a + b)`), `subL` (`as + ~bs + 1`), `bitL`, `notL`,
`eqC`/`ltC` and `eqW`/`ltW` (lexicographic from the most significant limb, compared
signed on it for a signed type), `mulL` (`[a₀ b₀, mulhi a₀ b₀ + a₀ b₁ + a₁ b₀]`),
`shlL`/`shrL`/`sarL` by a constant amount (`k = 0`, `k < 64`, `k ≥ 64`; the arithmetic
shift through the existing `((a + 2^63) >> j) - (2^63 >> j)`), `extL` (a word extended:
zeros, or the sign word `0 - (a >> 63)`), the casts (identity between `u128` and `i128`,
the normalised low limb to a narrower type). Refused: the division of 128-bit scalars, and
their shifts by an amount which is not a constant (dalek only shifts by literals).

**The proofs.** `CompileLLimbs.lean` (new), generic in the number of limbs: `limbsOf_mod`,
`addW_limbsOf` (by induction, the carry lemma `carryW_ofNat`), `notW_limbsOf` (the
complement is `2 ^ (64 n) - 1 - v`), `subW_limbsOf`, the bitwise operations (`bitW_limbsOf`
from `Nat.and_div_two_pow` and friends), `eqB_limbsOf`, `ltB_limbsOf`; on two limbs, from
the bridge `limbs2_bv` (the limbs of a 128-bit vector are its halves): `mulW_limbsOf` (on
the naturals, `ring`), the shifts (`bv_decide`, stated with the `UInt64` shifts so that the
counts are taken mod 64 as in L), the signed order (`bv_slt128`), the extensions and the
truncations (`bv_decide` per width); and the semantic lemmas of the IR's operations
(`limbs_uLit`, `scalarNat_bitop`, `limbs_bitNot`, `limbs_cast_*`, `wide_eq`, `wide_lt_u/i`;
in `CompileLOps.lean`: `wide_add/sub/mul/shl/shr/neg`). The cases: the literals, the
bitwise operations, the casts and `bne` in `CompileLExpr`, the ten comparisons (as
conditions and as words), `scalarBinop_case` and `neg_case` in `CompileLStmt`. The values of
the builders are pure and read the context by one lemma per builder over any property of
expressions closed under the constants, `bin` and `cmpw` (`Closed`, `condP`).

**Lessons.** `!a = b` parses as `!(a = b)`. A `bv_decide` lemma about shifts matches L only
when stated with the `UInt64` shifts (counts mod 64), not the `BitVec` ones. `IExpr.denote`
of a node does not unfold by `rfl` in a goal (`simp only [IExpr.denote]`). A rewrite with a
lemma whose right side carries a `Decidable` instance as an argument leaves a metavariable:
`exact congrArg …` instead. `UInt64.ofNat 1` and `1` do not match syntactically in a
rewrite. Restructuring proofs by script: a block ends at the first line indented no deeper
than its label, not at the next `|`.

**Validation.** `Aeneas.Deep` builds, no `sorry`, the axioms unchanged (and the new
`bv_decide` lemmas' native axioms); `Tests/L.lean` runs 21 new guards on the interpreter
(dalek's `m`, the carry and the borrow, the shifts left, logical and arithmetic, under and
over 64, the negation, the orders signed and unsigned, the literals, the casts).
`tests/lean` builds (4,060 jobs). Dalek (`build/dalek-trial/pipeline-L4d.sh`): L
**1,197/1,582** instances (1,177 in L.4c): the 20 functions of the 128-bit scalars all
compile, among them the field multiplication and squaring of the 64-bit backend
(`FieldElement51::mul`, `pow2k`, `square_limbs`, the helper `m`) and the scalar arithmetic
(`Scalar52::mul_internal`, `montgomery_reduce`, `Scalar::reduce`); C unchanged byte for
byte. (The report counts 18 more deep terms, 1,399/1,967: the test terms of
`Tests/L.lean` are in the environment.) The 385 others: 275 do not compile to the IR, 85
use `subtle::Choice`, 10 `step_by`, 9 builtin types with no layout, 6 take closures as
parameters.

**Next.** A layout for the opaque types given by the user (`subtle::Choice`, 85); `step_by`
(10); the front end (the 275); `DivOK`; automate `hcal`; L.5.

### L.5 In-place stores: the design (2026-12-10, proposed)

**Where the copies are.** L.4 compiles every store into a container (`arrayUpdate`,
`sliceUpdate`, the application of the backward function of a borrow) as an allocation,
a `copy64` of the container and the store: no block below `TOP` is ever written, so the
memory of a run only grows (`MemExt`), and the representation of a value is monotone.
On dalek: 331 copies, 485 allocations in 223 functions, 98 of them in loop bodies, so the
arena grows with the iterations. Aeneas compiles a loop body as a function of its own
taking the state as parameters (`f_loop_body`), so in-place stores pay off only if the
ownership of a container can pass through a call.

**The idea.** A store is done in place when the container is *owned* and *dead* after it;
otherwise the compiler copies, as now. So the discipline never refuses a program: it only
decides, site by site, between the in-place store and the copy, and the theorem covers both.
- *Dead*: the variable of the container does not occur in the rest of the body (its
  continuation, and the rest of the enclosing expression). The compiler computes it
  syntactically and marks the variable dead for the continuation, where a use is a
  compilation error (so the check is the compiler's, the proof only reads the mark).
- *Owned*: the blocks the value occupies are reachable from no other live variable.
  Sources: a fresh block (an array literal, `arrayRepeat`, the copy of a store, a store in
  place on an owned container), a parameter declared *consumed* (below), a move (`let w :=
  v` with `v` dead after). A variable read into another value while it stays live loses its
  ownership. Containers only at the top of a variable's type at first (not inside tuples or
  ADTs; a loop state is a tuple, but its pattern binds its components to variables).
- *Calls*: a function declares the parameters it may store into in place (*consumed*, a
  crate-wide fixpoint like `CPrint.ownOracle`); at a call, the caller passes an owned,
  dead-after container to a consumed parameter, or else a fresh copy. The callee may then
  write the blocks of its consumed parameters; nothing else below its initial `TOP`.
- *Loops*: a loop state component is owned across the iterations if it is owned at the
  entry and the body continues with an owned value for it (a fixpoint over the body, as
  M.0 does for its kills).

**The theorem.** The architecture of L.4 stays; three notions change.
- *Footprints*: `fp m l τ x ws`, the addresses of the heap the representation reads (the
  blocks of the containers, recursively), and `Rep_frame`: a representation survives any
  change of the memory outside its footprint (with the arena well formed). `Rep_mono`
  becomes the case "nothing below the old `TOP` changes". (As built in L.5a: a footprint
  is any set with the frame property, `Fp`, not a function.)
- *The context relation on the live variables*: `CtxRel` exempts the variables marked
  dead, and for the owned ones requires their footprints disjoint from the footprints of
  every other live variable.
- *Frames with a write set*: `Frame` (and `DestRes`) become "the memory changes only on
  fresh blocks and on the footprints of the owned variables the code consumed", which is
  disjoint from everything still live, so the relation of the rest of the context survives
  by `Rep_frame`. `MemExt` is the empty write set.
- *Callees*: `CalleeOKR` gains the consumed parameters: the argument words of those
  parameters occupy blocks disjoint from the others (the caller's obligation), and the
  callee's memory changes only above its initial `TOP` and in those blocks. A function
  with no consumed parameter has exactly the L.4 contract.

**Steps.**

| Step | Content | Effort |
|---|---|---|
| L.5a | footprints and `Rep_frame`; `Frame`/`DestRes` with a write set, every existing proof on the empty set (a refactoring, the theorems unchanged) | 1 week |
| L.5b | the analysis in the compiler (dead marks, owned flags, the decision per site), still copying everywhere; the report on dalek of the sites it would do in place | 1 week |
| L.5c | the stores in place within a function body: the compiler emits them, `CtxRel` on the live variables, the new cases (the setters of the borrows, `arrayUpdate`, `sliceUpdate`) | 2 to 3 weeks |
| L.5d | the consumed parameters: the contract in `CalleeOKR`, the copy or transfer at the calls, the crate theorem over the fixpoint | 1 to 2 weeks |
| L.5e | the loops: the ownership of the state across the iterations | 1 week |

About two months. `vecPush` stays a copy (in place needs a capacity word in the
representation of a vector, a later extension). The alternative route is phase M
(`execM`, a heap semantics of the IR with the simulation `execM_of_execU`, then the L
compiler proved against `execM`): it would also discharge the informal step of the C
printer, at about twice the cost.

### L.5a Footprints and write sets (2026-12-10)

**Write sets.** `MemExtW D m m'` (`CompileLCorrect`) is `MemExt` with the words below the
old `TOP` unchanged *outside `D`*, the heap addresses a store in place writes. `MemExt` is
now the abbreviation of the empty write set, so the existing proofs read it as before (two
constructions in `CompileLRun` gained an argument). Lemmas: `MemExtW.refl`, `trans` (one
write set; `mono` to a union first), `mono`, `MemExt.toW`, `toExt` (a write set at or above
the old `TOP` writes nothing below it), `heapWords_extW`. `FrameW D n N s₀ s₁`
(`CompileLRun`), with `Frame` its empty case: `FrameW.refl/trans/mono/mono_N/mono_W/
ofLoc/free_le`, and the `Frame.*` versions kept as one-line wrappers (field notation on a
`Frame` looks for `Frame.*`). `DestResW prog D` (`CompileLStmt`), with `DestRes` its empty
case: `DestResW.after/mono/weaken/ite_true/ite_false/while_cont_iter/while_done` and
`yield_ok` are generic in the write set; their callers changed only the name.

**Footprints.** `Fp W m l τ x ws S`: every extension which writes outside `S` keeps the
representation. A footprint is a set with this property, not computed. Lemmas: `Fp.rep`,
`Fp.mono`, `Fp.stable` (a footprint stays one after a write outside it, by `trans`),
`Rep_fp` (every representation has the footprint "below `TOP`", from `Rep_mono`: so a
fresh block avoids the footprints of every value that existed before it), `Fp_indep` (the
empty footprint of a representation independent of the memory), `Fp_block`, `Fp_slice`,
`Fp_vec`, `Fp_iter` (a container: its block `blockAt off (n * size)` and the footprints of
its elements, through `elems_fp`). `CtxRel_frameW` (`CompileLExpr`): the context relation
survives a frame whose write set avoids footprints of the context's variables.

**The store in place.** `exec_storeIn` (`CompileLRun`): the stores of an element into a
block below `TOP` extend the memory with the write set of the slot (`MemExtW.of_write`,
from the `WriteAbove` of `exec_storeWords` and the words past the slot unchanged), and the
slot holds the values. `Rep_set_array_in`, `Rep_set_slice_in`, `Rep_set_vec_in`
(`CompileLPrim`, through `elems_set_in`): after it, the same block represents the container
with the value at the index, given footprints of the other elements and of the value that
avoid the slot. L.5c composes the two for `arrayUpdate`, `sliceUpdate` and the setters of
the borrows.

**A change to the design.** A footprint *function* needs a footprint for each type
parameter in `WEnv` and the substitution lemmas over it (`inst`, `instW`, `Rep_subst`). A set
with the frame property needs none of that, and the ownership argument uses only two
facts: the values before an allocation avoid the fresh block (`Rep_fp`), and a
container's footprint is its block with its elements' footprints (`Fp_block`, …).

**Validation.** `Aeneas.Deep` builds, no `sorry`, the axioms unchanged; `fn_correct`,
`crate_correct` and the statements of the theorems before L.5a are unchanged (`ExprRes`,
`StmtRes`, `CondRes` and `CalleeOKR` keep the empty write set until L.5c and L.5d).
`Tests/L.lean` builds, `tests/lean` builds (4,060 jobs). The compiler did not change, so
neither do the C and the L of dalek. ≈ 15,700 proof lines (+310).

**Next.** L.5b: the analysis in the compiler (dead marks, owned flags, the decision per
site), still copying everywhere, and the report on dalek.

### L.5b The analysis of the stores in place (2026-12-10)

**A separate pass.** `Aeneas/Deep/CompileLOwn.lean` (new, ≈ 800 lines, computable,
untrusted) decides, at every store of every instance the compiler compiles, whether it could
be done in place. The compiler does not use the decisions yet: it still copies at every
store, and `#deep_l` reports (a summary per configuration in the log, the decisions of each
instance as `# stores:` comments in the `.l` file, which con-agua's parser skips;
`CompileL.Outcome` now lists the instances compiled). I chose a pass of its own rather
than dead marks and owned flags in the compiler's context: the compiler and its proofs stay
untouched until L.5c, which brings the same rules into the compiler next to the proofs that
need them.

**The analysis.** An alias analysis by abstract values (`AV`): the *roots* (abstract blocks
of the arena) a value may reference and, for a container, the root of its own block;
tuples and structures by component; a `ControlFlow` as two alternatives which never
coexist; the backward function of a borrow by the container it captured. A store into a
container read through a variable `v` (possibly under projections) is in place when `v`
occurs once in the statement and not after it (*dead*), and the root of the block is
known, not pinned, and referenced by no other variable occurring in the statement or after
it (*owned*). *Pinned* roots are the blocks the body does not own: parameters, call results,
loop states, as the configuration says. Only a container's own block is written (by a store
or by a callee it is transferred to); the blocks of its elements stay pinned.

**Three configurations** (`Mode`), one per later step:
- *L.5c, within functions*: parameters, call results and loop states pinned.
- *L.5d, consumed parameters and calls*: a parameter is consumed when the body stores into
  its block in place or transfers it to a consumed parameter of a callee; at a call, the
  argument of a consumed parameter is transferred when owned and dead after the call,
  copied otherwise; the result of a call is owned when the arguments it may return are.
  Each callee has a summary (`Summ`): its consumed parameters, the parameters each component
  of its result may reference (a tree mirroring the result), whether the containers of its
  result are in distinct blocks: the contract L.5d proves per function. A crate-wide
  fixpoint, callees first. A parameter is consumed only when some call transfers to it
  (otherwise every caller would copy where the function copies once): the others are
  pinned and the fixpoint repeated.
- *L.5e, loop states*: a component of the state is owned across the iterations when every
  `continue` gives it an owned block (a fixpoint over the body); a state not owned at the
  entry is copied there, once per run of the loop, when the body uses it in place.

**Dalek.** 331 stores in the 1,197 instances (291 `arrayUpdate`, 12 setters of borrows, 4
`sliceUpdate`, 24 `vecPush`), 104 of them in loop functions and their bodies:

| Configuration | In place | In loops | Stores still copying | Copies added |
|---|---|---|---|---|
| L.5c, within functions | 217 | 2/104 | 114 (83 parameters, 24 pushes, 7 call results) | none |
| L.5d, consumed parameters and calls | 228 | 2/104 | 103 | 40 at calls (24 transfers); 6 parameters consumed |
| L.5e, loop states | 306 | 80/104 | 25 (24 pushes, 1 parameter) | 136 at calls (198 transfers), 31 at loop entries; 146 parameters consumed |

L.5c alone gets two thirds of the stores: the arrays a function builds and fills
(`[0; n]` then stores, as in `mul_internal`, `square_internal`, `to_bytes`). The stores in
loops are in the loop bodies, functions of their own storing into their parameters: L.5d
alone barely helps, as the state of the loop is not owned and every iteration copies at the
call to the body. With L.5e every store but the pushes is in place, and a loop copies its
state at most once, at its entry. The copies at calls are almost all one pattern, `&a + &b`
and `square` (`let mut output = *self; output += rhs`): the function consumes its
parameter, and the callers which keep their value copy at the call. That moves the copy the
function would have made, one per call either way, out of the function; 4 of these copies
are in loops. The static counts understate the gain: L.4 copies at each store, so per
iteration of a loop and per store into a fresh array, where L.5e copies once per loop run
and per call at most.

**Validation.** `Aeneas.Deep` builds. `Tests/L.lean` has 8 new guards on the decisions: a
fresh array stored into through a borrow and through two updates is in place; the array
read after the store is a copy (live after); an alias read after is a copy (aliased); a
parameter is a copy, in place when consumed; `as_mut_slice` is a copy (its backward function
references the block). It also has 3 new runs (the compiler still copies). `tests/lean`
builds. The `loops` crate: 0/4 in place within functions, 4/4 with loop states (each of the
three loops copies its state at the entry and transfers it to its body at each iteration).
Dalek: the L program and the C unchanged (the compiler did not change); `#deep_l` takes
about the same time (1 min 44 s, the analysis of the three configurations included).

**Lessons.** The two payloads of a `ControlFlow` are alternatives: as components, the
result of every loop body looks like it reuses its blocks. A callee's result may reference
only the arguments its summary says, component by component: the coarse "any argument" makes
two loop states alias as soon as they pass through the body. A pinned root must never mark
its parameter consumed (the refusal fixpoint did not terminate: a refused parameter was
still marked consumed through the blocks of its elements).

**Next.** L.5c: the compiler does the stores in place within a function, by the rules of
`storeAt`, with the abstract values next to the locals in its context; the theorem relates
the roots to footprints (`Fp`, L.5a): the representation of every live variable is in the
blocks of its roots, the blocks of distinct owned roots are disjoint, and `CtxRel` holds on
the live variables.

### L.5c The stores in place within a function (2026-12-10)

**The compiler** (`CompileL.lean`). `stmt` takes the owned block of the context (`Own`, a
list of variables by index: the first holds an array of scalars in a block which no other
representation reads, the others are its dead aliases, the variables consumed by the stores
in place before; `[]` when none). The call `Array.update a i x` is compiled in place
(`primInPlace`: the stores of the element into the block of `a`, the value the offset of
the block) when `a` holds the owned block, is read nowhere else in the call, has the type
of the result, an array of scalars (`inPlaceArgs`). The block passes along the chains of
bindings: `let p ← s; k` gives `s` the owned block when `s` stores in place into it and its
variable is not read by `k` (`ownBound`), and `k` the result of that store (the consumed
variable joins the dead aliases), or the fresh block of a store by copy, or the owned block
before when the bound value has no block (`Ty.flatB`: scalars, booleans, units, characters,
tuples of those), or none (`ownCont`; `ownLet` for `let p := e`). The other statements give
their parts no owned block. One block at a time: on dalek, the analysis finds no function
where a second would help.

**The theorem.** `fn_correct` and `crate_correct` keep their statements. Underneath:
- *The irrelevance of the dead variables* (`IRFree.lean`, new): the variables a term of the
  IR reads (`fvs`, structural), and `Stmt.execU_agree`: two environments which agree on them
  give the same value.
- *The statement theorem with an owned block* (`StmtResO`, `CompileLInPlace.lean`, new): its
  precondition is a state related to an environment `env'` which agrees with the real one on
  the variables of the statement (the dead aliases may hold other values), with the owned
  block (`OwnInv`: the first variable an array of scalars whose locals hold the offset of its
  block; the dead aliases the same type and the same words; every other variable a footprint
  below the top which avoids the block); the run writes, below the old top, only the block
  (`OwnBlock`, the write set of `DestResW`). The induction proves `StmtResO` for any owned
  block; the cases which do not use it keep their proofs of L.4, converted by irrelevance
  (`StmtRes.toO`), and `StmtResO.toRes` gives back the theorem of L.4 without owned block.
- *The cases*: `inplace_case` (the store in place: the arguments as for a primitive,
  `inplace_run` on the block with `exec_storeIn` and `Rep_set_array_in` of L.5a, the
  elements and the value footprint-free since they resolve to scalars), `letVal_case`,
  `letStmt_case` (the owned block past the new variables, `OwnInv_bindFlat`, or demoted),
  `bindStmt_case` (the three decisions: in place, `inplace_post`: the result holds the block,
  the consumed variable and its aliases take the updated value, the others keep their
  representations by their footprints; by copy, `copy_run`: the fresh block above the old top
  becomes owned, every other footprint is below it; the others as `letStmt`).
- `prim_prelude` is split (`prim_args`: the arguments at the substituted signature and the
  model, shared with `inplace_prelude`); `copyStoreV_run` states that its block is fresh;
  `exec_storeIn` the top of the arena unchanged.

**Dalek.** The compiler stores in place at 199 of the 331 store sites: the L program
allocates at 286 sites instead of 485 and copies a block at 132 instead of 331 (e.g.
`Scalar52::mul_internal`, 10 allocations down to 2: the array `[0; 9]` and one copy;
`FieldElement51::reduce`, 10 down to 1: the copy of its parameter). The model of these rules
in the analysis (`strict`) finds 195, being more conservative in four places. The C is
unchanged; the L program parses back; `tests/lean` builds (4,066 jobs).

**Validation.** `Aeneas.Deep` builds, no `sorry`, the axioms unchanged. `Tests/L.lean`: the
programs of the analysis guards now run with the stores in place (`fill3`: one copy of
`[x; 4]`, then the stores of 2 and 3 into the copy; `update_keep`: a copy, the array before
the update being read after). ≈ 17,600 proof lines (+1,900).

**Lessons.** `subst` keeps the variable of the left side when the right one is a variable
(`obtain rfl : a = b` loses `b`): state equations in the direction of the name to keep.
`cases` on the IR introduces the fields in dependency order, not in the declaration's
(`appVar`: `α a f`), so `rename_i` must follow it. A `first | a | b` whose `a` makes
progress without closing the goal stops there (`done` at the end of each alternative). Field
notation on an `abbrev` of `List` looks up `List.*` (`Own.shift own 1`, not `own.shift 1`).
The proofs of the cases are lemmas taking the induction hypothesis (`letVal_case`, …), which
keeps the elaboration of the main induction small.

**Next.** L.5d: the consumed parameters (`CalleeOKR` gains the contract of the summaries of
the analysis: the parameters a function may store into, those its result may reference),
the transfer or the copy at the calls; then L.5e, the loop states.

### L.5d Ownership for all values: the design (2026-12-10, proposed)

**Why L.5c does not extend.** The analysis, configured with the rules of the compiler and
each later step on top, finds 195 stores in place (the compiler 199), 199 with the owned
block passed into branches, 198 with consumed parameters and the transfers at calls, 210
with owned loop states (14 of the 104 stores in loops); its own rules give 217, 228 and 306
(80 in loops). The gap is in the rules of L.5c, not in the steps on top: one block at a
time, of an array of scalars; no store through `index_mut`; and every binding of a value
with blocks which is not a store demotes the owned block, because the proof does not know
which blocks a value references. A loop state is a tuple bound by a pattern, a loop body
binds call results and borrows: the owned block never survives an iteration.

**The design.** Five steps, each a refactoring which keeps `fn_correct` and `crate_correct`.
- *G1, the context relation on the live variables.* `CtxRel` takes the set of the live
  variables (by index) and relates only those; `ExprRes`, `CondRes` and `StmtRes` take it
  too, and the theorems hold for any set containing the variables the term reads (`fvs`,
  `IRFree.lean`). A variable whose block a store in place writes is dead after it: the
  context relation of the continuation does not mention it. L.5c then needs neither the
  environment which agrees on the variables read (`StmtResO`) nor the dead aliases of
  `Own`.
- *G2, the footprint of every value.* `fpW m l ws`, the words of the arena the
  representation at the layout `l` by the words `ws` reads, computed from the layout (a
  block and the footprints of its elements; a tuple, an ADT by its tag, a `ControlFlow` by
  its tag, a setter by its container: the union of the components), with `Rep_fpW`: it is a
  footprint (`Fp`, L.5a), and stable under the extensions which write outside it. Every
  theorem of the expressions and statements gains a provenance: the footprint of the value
  is within the footprints of the live variables and the blocks the run allocated. Each case
  proves it from its parts (a projection is within its tuple, an element within its
  container, a copy is fresh); a callee states it of its result, relative to its arguments.
- *G3, owned locals.* The owned blocks are designated by the L locals which hold their
  offsets, with their extents (`own : List (Nat × Nat)`, replacing `Own`): the blocks are
  pairwise disjoint, and the *residual footprint* of every live variable (its footprint
  without the blocks at its owned locals, their elements included) avoids all of them. A
  store (`Array.update`, the setter of a borrow applied) is in place when the words of its
  container are an owned local, read once, of a variable dead after it; the container is any
  array (its elements stay shared: their footprints avoid every owned block), reached
  through projections and tuples. Ownership follows the locals: binding a value whose words
  are locals (a variable, a projection, a tuple, a constructor, `continue`) moves the owned
  locals of the variables dead after it to the new locals; a store keeps its block, a copy,
  an array literal and `repeat` give fresh owned blocks; any other binding demotes the owned
  locals of the variables it reads only, the others keeping theirs by the provenance of G2.
  The borrow passes the owned container to its backward function. Into branches: the
  result is owned at the locals of the destination owned after every branch.
- *G4, calls.* Each function has a summary, an oracle of the compiler as `CPrint.ownOracle`
  is of the C printer (the fixpoint of the analysis): its consumed parameters and the owned
  positions of its result. `CalleeOKR` gains the contract: from arguments whose consumed
  positions hold pairwise disjoint blocks which the residual footprints of all the arguments
  avoid, the callee writes below its initial top only in those blocks, its result is within
  the footprints of its arguments and fresh blocks, and owned at the positions of the
  summary, in consumed or fresh blocks. At a call the argument of a consumed parameter is
  transferred when owned and dead after, otherwise copied; the compiler checks each body
  against its own summary, and the crate theorem holds for any summaries it accepts.
- *G5, loops.* The owned locals of the state: owned at the entry (transferred, or a copy),
  and the body gives them back owned in its `continue` (a fixpoint in the compiler: a
  position the body does not give back owned is dropped and the body compiled again); the
  invariant of the iterations is the one of G3 on the state's locals, the variables of the
  context the body reads staying shared.

| Step | Content | Effort | Dalek (in place) |
|---|---|---|---|
| G1 | `CtxRel` on the live variables, through every theorem; L.5c without environment agreement and aliases | 1 week | 199 |
| G2 | computed footprints, the provenance of every value in every case | 2 weeks | 199 |
| G3 | owned locals: arrays of any element, projections and tuples, setters, branches | 2 weeks | ≈ 217 |
| G4 | calls: summaries, contract, transfers and copies, crate theorem | 1 to 2 weeks | ≈ 228 |
| G5 | loops: owned states | 1 week | ≈ 306 |

**Risks.** G2 touches every case of the expression and statement theorems (≈ 12,000 lines):
a few lemmas on `fpW` (union, sub-list, element, fresh) must carry it, the cases staying
lemmas of their own so that the main inductions elaborate. A slice has its extent in a
local (`sliceUpdate`, 4 sites): arrays only at first. `vecPush` stays a copy. The summaries
of G4 must stay computable on dalek within the time of `#deep_l` (the analysis of the three
configurations takes seconds).

### L.5d G1 The context relation on the live variables (2026-12-11)

**The relation.** `CtxRel W resolve ctx lv env s` relates the *live* variables only (`lv`,
a set of indices); `CtxRel.mono` drops some. `ExprRes`, `CondRes` and `StmtRes` take the
live set, and the theorems hold for any set containing the variables the term reads
(`ExprP`, `ExprsP`, `CondP`, `CondWP`, `StmtP`, `BranchesP`: `∀ lv, (∀ i ∈ e.fvs, lv i) →
…`). The parts of a term are proved with the same set, the continuations under `n`
binders with `liveExt n lv` (the new variables, and the live ones of the context;
`liveExt_of_down`), the variables a pattern binds all live (`fun _ => True`). The case
lemmas of `CompileLStmt` take the inclusion of the variables of their parts
(`scalarBinop_case`: `∀ i ∈ a.fvs ++ b.fvs, lv i`, …). `fn_correct` and `crate_correct`
are unchanged; `stmt_correct` takes a live set.

**L.5c simplified.** `StmtResO` relates the state to the real environment on the
variables of the statement, where L.5c related it to an environment agreeing with the real
one on them, the dead aliases of the owned block holding its new value (`Env.setAll`).
`OwnInv` constrains the live variables only. After a store in place, the variable of the
store and its aliases are not live in the continuation (`inplace_post` takes the fact,
`lv'`), so they need no value. The irrelevance of the other variables (`Env.Agree`,
`Stmt.execU_agree`, ≈ 200 lines of `IRFree.lean`) had no other use and is gone.

**Validation.** `Aeneas.Deep` builds, no `sorry`, the axioms unchanged; `Tests/L.lean`
builds, `tests/lean` builds (4,066 jobs); the compiler did not change (the L program and
the C of dalek unchanged). The six
files concerned shrink from 13,538 to 13,319 lines; ≈ 17,400 proof lines in all.

**Lessons.** `L` cannot name a variable: it is the namespace of the language (`L.Mem`
would become a projection), hence `lv`. The 80 calls of the induction hypotheses in the
expression theorem took their new arguments by a script (the variable of the part follows
`ctx hctxb`); their side condition is a tactic macro (`fvs_sub`, with `hygiene false` to
reach `hlv`). `liveExt` is an `abbrev`, else `fun _ _ _ => trivial` does not elaborate
against it. A fact on a term which a proof destructs (`cases s`) is stated before the
destruction (`hlvs`, `hlvk0` in `bindStmt_case`): it follows the substitutions, where
naming the destructed term afterwards fails on the variables `subst` removed.

**Next.** G2: the computed footprints (`fpW`) and the provenance of every value.

### L.5d G2 The footprint of every value (2026-12-11)

**The footprints.** `CompileLFoot.lean` (new): `fpW m l ws`, the words of the arena the
representation at the layout `l` by the words `ws` reads, computed from the layout: a
block (array, slice, vector, iterator) is its extent and the footprints of its elements
(`heapWords`); a tuple the union of its components; an ADT the fields of the variant its
tag names (the tag is a word: `layoutAt` now refuses 2^64 variants or more,
`layoutAt_adt_len`); a `ControlFlow` its tag's side; a setter or a backward function its
container. `FpW W m l τ x ws`: the footprint is below the top of the arena, and an
extension which writes outside it keeps the representation and the footprint (`fp_aux`,
by the induction of `Rep` on the computed layouts; `Rep_fpW_inst` at the instances, for
plain descriptors).

**The provenance, as a frame.** The theorems take a frame `fr`: words below the top of
the arena which the footprints of the live variables avoid; the values they produce avoid
it too. `CtxRel` is a structure (`ok`, `vars`, `below`, `fp`), `Rel`/`RelEnv` are on
`RepF W fr m l τ x ws` (the representation and, for a plain descriptor, its `FpW` and the
avoidance; conditional, so that `Mono` and the non-plain intermediate values need
nothing). This is the provenance of the design (take for the frame the words below the
top outside the footprints of the live variables) without the set algebra: a projection
avoids what its tuple avoids, an element what its container avoids (`elem_block_avoid`,
`elem_slice_avoid`, `elemsFp_elem`), a copy is a fresh block above the old top
(`elemsFp_fresh`), a value without containers reads nothing (`fpW_noBlock`,
`RepF.of_rep_noBlock`), an iterator reads its slice (`fpW_iter_of_slice`,
`fpW_iter_block`, `fpW_iter_some/none`), a borrowed element and its setter their
container (`fpW_borrow`, `fpW_to_slice`). Every case of `expr_correct_aux` and of
`CompileLStmt` proves the avoidance of its value.

**The callee contracts.** `CalleeOK`/`CalleeOKR` are frame-parametric: for any frame
below the top which the footprints of the arguments avoid (`RepEnvF`), the footprint of
the result avoids it. A first version stated the provenance (the footprint of the result
within the arguments' and above the old top); `fn_correct` cannot prove it from the
statement theorem: the frame it needs, the caller's arena below its top outside the
arguments, depends on the arena, which comes after the arena bound `Nb` (`∃ Nb, ∀ mem`),
while the statement theorem gives `Nb` after the frame. With the frame in the contract,
each call site instantiates it at its own (`hrun fr`), and `ExprRes.call`/`callR` need no
footprint reasoning. `tests/lean/Modinv/Example.lean` instantiates `fn_correct` at the
empty frame.

**L.5c on G2.** `OwnInv` gains, for each plain live variable outside the owned group, its
`FpW` and the avoidance of the owned block by its computed footprint: after a store in
place the continuation's `CtxRel.fp` follows by the stability of `FpW` under writes in the
block (`inplace_post`, which now takes the context relation before the store). Variables
bound to values without blocks read nothing (`flat_noBlock`, `FpW_flat`); the semantic
footprints `Fp` of L.5a stay for the non-plain variables until G3 replaces the invariant.
`copy_run`, `inplace_run` give `RepF`.

**Validation.** `Aeneas` builds, no `sorry`, the axioms unchanged (`propext`,
`Classical.choice`, `Quot.sound`, the native axioms of `bv_decide`); `Tests/L.lean`
builds; `tests/lean` builds (4,068 jobs); the L program of dalek unchanged (1,197/1,582
functions, `build/dalek-trial/pipeline-G2.sh`). The theorem files grow from 13,319 to
13,855 lines, plus `CompileLFoot.lean` (1,014): ≈ 19,000 proof lines in all.

**Lessons.** A frame which depends on the memory cannot be chosen where an existential
bound precedes the memory (`∃ Nb, ∀ mem`): parametrise the contract by the frame and let
each user choose it, rather than quantify the frame inside every result. `RepF` holds the
footprint only for plain descriptors, which kept the closures and the intermediate values
of the expression theorem out of it. An invariant destructured positionally (`obtain ⟨…⟩
:= hsafe …`) breaks at every site when it gains a conjunct: the scripts patched the
patterns, and `hnew`/`hnewb` factor the owned-block arguments that several fields reuse.
`[x].length` over an unreduced `Ty.denote` element type is not rewritten by
`List.length_cons`; `Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm)` closes by defeq. A `rw … at
hl` inside the proof of a `have` leaves the outer `hl` intact (the cases reuse it for
`RepF.of_rep`).

**Next.** G3: owned locals (arrays of any element, projections and tuples, setters,
branches), the residual footprint of the live variables avoiding the owned blocks.

### L.5d G3 Owned blocks: the plan (2026-12-11)

**What pays within functions.** The analysis, with its general rules within a function
(217 stores in place on dalek) against the compiler's (199), differs on 18 stores in 9
functions (`build/dalek-trial/OwnDiff.lean`): the first store into an array literal or an
`Array.repeat` (`to_bytes`, `mul_internal`, `square_inner`, …: 8), and the stores of
`FieldElement2625::from_bytes` (10), where binding a slice of the parameter demotes the
owned `repeat` array. Nested elements, projections, setters and branches add nothing within
functions on dalek: their stores are into parameters, call results or loop states, which G4
and G5 own. Hence the order:
- *G3.0, the frame after the bound.* The value of a store or a binding must avoid the owned
  blocks of the variables it does not read: a frame which depends on the state (the owned
  blocks are read off the locals). The theorems fix the frame before the arena bound and
  the state (`∃ Nb, ∀ s₀` under a fixed `fr`); they hold for every frame with the same
  bound, so the frame moves inside: `ExprRes`, `CondRes`, `StmtRes`, `StmtResO` and the
  callee contracts become `∃ Nb, ∀ fr s₀, CtxRel … fr … → … RepF fr …`, the relations of
  the values frame-indexed (`Rel W₀ R C l τ val : (Nat → Prop) → WRel`). No compiler change.
- *G3.1, owned arrays.* `Own` is the set of the owner variables, each an array of any
  element (one local, its block), the blocks pairwise disjoint; the footprint of every
  other live variable avoids them all, and so do the footprints of the elements of every
  owned array. A store in place needs the owner dead after and not read by the index and
  the value; the value avoids the blocks of the owners it does not read (the frame of G3.0
  at the state), those it reads are demoted. Fresh owned blocks: a copy, an array literal,
  `Array.repeat` (their run lemmas expose the block above the old top). A binding keeps the
  owners it does not read, moves an owner bound by a variable pattern to a variable dead
  after it, and demotes the others. Target: 217 on dalek.
- *G3.2, owned components* (with G4/G5, where they pay): owned locals inside tuples and
  structures (projections), the setter of a borrow, the result of a branch.

### L.5d G3.0 and G3.1 The frame after the bound; owned arrays (2026-12-11)

**G3.0, the frame after the bound.** The relations of the values are frame-indexed
(`WRel W₀ R C Γ := (Nat → Prop) → Env → Mem → Words → Prop`, `Rel W₀ R C l τ val`,
`RelEnv`), and `ExprRes`, `CondRes`, `StmtRes`, `StmtResO`, `copyStoreV_run`, `loop_run`,
`borrow_finish` give their bound before the frame: `∃ Nb, ∀ fr s₀, CtxRel … fr … → …`; the
induction statements (`ExprP`, …, `StmtPO`) no longer quantify the frame. The callee
contracts are uniform (`∀ xs, ∃ Nb, ∀ fr mem ws`), so `fn_correct` proves them from the
statement theorem directly. A mechanical refactoring of ≈ 300 sites: the producers bind the
frame (`fun fr s₀ hc hfree`), the consumers pass it on, the callbacks of `congr`/`map`/`seq2`
take it first (scripts, then the errors one by one).

**G3.1, owned arrays.** The compiler (`CompileL.lean`): `Own` is the set of the owner
variables, each an array of scalars; `inPlaceArgs` stores in place into any of them
(`own.contains a`), `ownBound` gives the bound statement the one block it stores into
(`storeVar`), and the continuation gets `ownCont`: after a store in place the result owns the
block (`0 :: Own.shift (own.erase a) 1`, the other owners kept); otherwise `ownBind`: a fresh
array of scalars bound to a variable owns its block (a store by copy, or a value whose
variables are all of descriptors without blocks: `flatVars`, e.g. `Array.repeat`, an array
literal, a call on scalars), a value without blocks keeps every owner, any other value keeps
the owners it does not read (by the frame of G3.0). The aliases of L.5c are gone.

The theorem (`CompileLInPlace.lean`): `OwnInv` holds the owners' blocks (`BlockOf`, below
the top of the arena), pairwise disjoint, and, for every other live variable, its
footprint (`Fp`, and its computed one when plain) avoiding all of them; `OwnBlock` is their
union. A binding runs its value at the frame of `bindFrame` — the arena below the old top
for a fresh array (`CtxRel.flat`: variables without blocks read nothing), or the frame and
the blocks of the owners it does not read (`CtxRel.keep`, by `owner_fp`: an owner's
footprint is its block) — chosen at the state, which G3.0 allows; `bind_cont` gives the
continuation its context relation and owned blocks (`OwnInv_fresh`, `OwnInv.restrict`,
`OwnInv_append`) for `letVal_case`, `letStmt_case` and the two non-in-place branches of
`bindStmt_case`. `inplace_post` keeps the other owners (their blocks disjoint from the one
written). The statement theorem with owned blocks no longer needs its dead aliases unread.

**Dalek.** The compiler stores in place at 218 of the 331 store sites (199 before): the L
program copies a block at 113 sites instead of 132 and allocates at 266 instead of 285, in
the 9 functions the analysis predicted (`FieldElement2625::from_bytes`, 10 copies down to 0;
the `to_bytes` functions, `square_inner`, `mul_internal`, `mul`, `Scalar::from`); the
analysis's general rules within functions give 217. `Tests/L.lean`: `[x; 4]` is fresh, so
`fresh_update2` and `fill3` now store into it without any copy (their guards updated).

**Validation.** `Aeneas` builds, no `sorry`, the axioms unchanged; `Tests/L.lean` builds;
`tests/lean` builds (4,068 jobs). `CompileLInPlace.lean` grows from 2,178 to 2,503 lines;
≈ 19,300 proof lines in all.

**Lessons.** A frame that a proof chooses at the state needs the bound quantified before
it: with `∃ Nb, ∀ fr s₀`, a frame is a run-time argument of every result, and provenance
is free. A value whose variables have no blocks is fresh: its footprint avoids the arena
below the old top, the strongest frame of all (no special lemma for `repeat` or literals).
Factoring the three ownership outcomes of a binding (`bindFrame`, `bind_cont`) kept the
three binding cases short. `subst h` with `h : τa = α` eliminates `α`: `subst τa` names the
variable to drop.

**Next.** G3.2 (owned components: tuples, structures and projections, the setter of a
borrow, the result of a branch) pays with the calls and the loops: G4, then G5, bringing it
in where they need it.

### L.5d G3.2 Owned components: the design (2026-12-12)

**What the sites need.** Of dalek's 307 array and slice stores (`build/dalek-trial/StoreShapes.lean`),
none goes through a projection (every container is a variable); 241 are into arrays of
scalars, 50 into arrays of arrays (all in loops), 12 through the setter of a borrow and 4
into slices (all in loops). The loops call their bodies, which return `cont (a, b, …)`
from a `match`, as functions. So G4 and G5 need from G3.2: owned *positions* in values
(tuples, `continue`/`break` payloads, call results), owned arrays of any element, the
ownership of the result of a statement (after a chain or a branch), and the setters.
Projections are left out (no site); slices too (arrays only, as planned).

**Owned locals.** `Own` becomes a list of owned locals with their extents
(`List (Nat × Nat)`): `OwnBlock own s` is the union of the blocks at those locals. The
*residual footprint* `fpWO m l ws os` (`CompileLFoot.lean`) is the footprint without the
top-level blocks at the positions of `ws` flagged owned in `os` (with their extents), the
footprints of their elements included; `fpW` is within the residual and the flagged
blocks. `OwnInv`: the owned locals are locals of the context, below the top, pairwise
disjoint; an owned local is held by at most one live variable; the residual footprint of
every live variable (its owned locals flagged) avoids every owned block.

**The statement theorem.** A statement receives the owned locals it may consume (those of
variables dead after it); it writes, below the old top, only their blocks, and its result
comes with owned positions (`out`): blocks consumed or fresh, pairwise disjoint, which its
residual footprint avoids. The compiler returns `out` with the statements. A chain gives
its bound statement the owned locals of the variables its continuation does not read, and
its continuation the others it does not alias (by the frame of G3.0) and the owned
positions of the bound value at the pattern's locals. Producers of owned positions: a store
in place (the block of the container), a store by copy (fresh, any element), a value whose
variables have no blocks (fresh arrays of elements without blocks), a value built from
variables (`var`, tuples, constructors, `continue`/`break`) which moves their consumable
owned locals, a branch (the positions owned in every branch). The setter of a borrow takes
the owned container; applying it (`let x := f v`) stores in place.

**Stages.** (1) `fpWO` and its lemmas; (2) owned locals, arrays of any element, the
decisions of G3.1 (dalek 218); (3) owned results: moves and branches; (4) setters.

### L.5d G3.2 Owned locals and owned results, stages 1 to 3 (2026-12-12)

**Stage 1, residual footprints** (`CompileLFoot.lean`). An ownership predicate on the
positions of a value (`P j e`: the block of `e` words whose offset is word `j` is owned);
`ownAt` (position `j` is an active block start of `e` words, in the variants the tags
select), `ownW` (the owned blocks: at the owned active block starts), `fpWO` (the residual
footprint: without them, their elements kept). The footprint is their union (`fpW_split`);
fewer owned positions, a larger residual footprint by the blocks no longer owned
(`fpWO_mono`); the owned blocks by position (`ownW_iff`), the extent of a position unique
(`ownAt_unique`, by the disjoint ranges of the variants), memories which agree on the
footprint give the same footprints (`fpW_agree`, `fpWO_agree`); the residual footprints of
tuples, `continue`/`break` words, ADT words, single blocks; the static blocks of a layout
(`staticBlocks`: through tuples, structures, setters), active whatever the words.

**Stage 2, owned locals** (`CompileL.lean`, `CompileLInPlace.lean`). `Own` is a list of
owned locals with the extents of their blocks (no longer variables): `OwnBlock own s` reads
the blocks off the locals, so binders do not shift it. `OwnInv`: distinct locals of the
context, blocks below the top and pairwise disjoint, and the residual footprint of every
live variable (its owned locals flagged, `ownP`) avoiding every owned block. A statement
receives the owned locals not held by the variables read after it (`Own.unread`); a
binding passes on those its continuation reads and its value does not, all of them when the
value has no block (`Own.kept`), and gives a variable pattern the owned positions of the
value at the static blocks of its layout (`Own.bound`, `bindOwn`; a tuple pattern gets none
yet). The store in place takes
any element (`inplace_run`: the elements and the value stored avoid the block, the latter by
running the other arguments at the frame of the block and identifying the runs,
`RunsTo.det`), the store by copy gives a fresh block for any element (`copyStoreV_run`
exposes the arena before the copy: the elements are below the block). The statement
theorem: `StmtResO … own S d ss st' l out val`, its value owning `out` (`OutOK`: the owned
blocks below the top, owned before or fresh, pairwise disjoint, the residual footprint
avoiding them, words for the layout). `bind_cont` gives the continuation of any binding its
context relation and owned locals; the three binding cases share it (`bindS_run`).

**Stage 3, owned results.** `stmt` returns the owned positions of its value: a store in
place (the block of the container), a store by copy (fresh), a value reading variables
without blocks (a fresh array of elements without blocks), a move (`valOut`: variables,
tuples, `continue`/`break` of such, at a plain descriptor; the words read off an owned
local once, `moveOut`), a branch (`ite`, `switch`: the positions owned by every branch,
`outMerge`; the branches compiled with the owned locals, those of a `switch` minus the ones
its scrutinee reads). The proofs: `move_decomp` (the residual footprint of a moved value is
within that of one of its variables, at its offset) and `move_ok`; `ite_case`,
`switch_caseO` with `BranchesPO` (the fields at the frame of the owned blocks).

**Validation.** `Aeneas` builds, no `sorry`, the axioms unchanged. The L program of dalek
is byte-identical to G3.1's (218 of the 331 stores in place, 113 copies, 266 allocations):
the stores the new rules reach are in loop bodies and callees, which G4 and G5 will own.
`Tests/L.lean`: an array of arrays (`nested_update2`: the copy of `[r; 2]` owns its block,
the next update stores into it), a rename (`move_update`), a branch storing in place in both
arms (`branch_update`), all without the copies G3.1 made. `tests/lean` builds (4,068 jobs).
`CompileLInPlace.lean` grows from 2,503 to 3,352 lines, `CompileLFoot.lean` from 1,014 to
1,968; ≈ 21,000 proof lines.

**Lessons.** Owned locals rather than owned variables made the binders free (no shifts) and
let a value own positions inside it. An ownership predicate on positions with the layout's
extents, the residual footprint defined by the same recursion as the footprint, made the
split exact. A run computed twice at two frames is one run (`RunsTo.det`): the frame of a
part of the arguments of a call is cheap. Stating the statement theorem's result as
`OutOK` on the words, not on the values, kept every case local.

**Not done: stage 4 (setters).** A borrow binds `(x, back)`, a tuple pattern: passing the
owned block of the container to `back` needs ownership through tuple patterns (the static
positions of each variable of the pattern, a decomposition of the residual footprint along
the pattern, as `bindPat_ctx` does for the footprint), which G4 needs too (`let (a, b) ← f x`)
and G5 (the loop state). Then `let a := back v` with `back` owning its container stores in
place (the store of `inplace_run`, the container and the index read off the setter's
locals). On dalek the 12 setter stores are all in loop bodies.

**Next.** Ownership through tuple patterns and stage 4, then G4 (calls) and G5 (loops),
where the owned positions pay.

### L.5d G3.2 Tuple patterns and the setters of borrows (2026-12-12)

**Tuple patterns** (`CompileL.lean`, `CompileLFoot.lean`, `CompileLInPlace.lean`). A
binding gives the owned positions of its value to the variables of any pattern, no longer a
variable pattern only: `Own.bound vs lα ls out` keeps a static block of the value's layout
when its local is one of a pattern variable's (`vs`, the locals `bindPat` gives the
variables). `PosSub ly lα o` (a layout at an offset of another, through tuples: its residual
footprints and active block starts are within the other's, `refl`, `trans`, `head`, `tail`)
and `bindPat_pos` (each variable's locals are the component of the value at an offset
`o`, its layout `PosSub` of the value's) give `bind_cont` the residual footprint of every
bound variable: within the value's (the positions shifted by `o`), or an owned block start
of the value, which the variable owns or whose block is disjoint from the variable's.

**Borrows** (`borrowOut`, `borrowOwn`). `(x, back) ← index_mut a i` on an array of
elements without blocks, `a` a variable whose local holds an owned block covering it, the
local read nowhere else in the borrow nor after it: the pair owns the position of the
setter's array (`[(le.size, n * le.size)]`); the continuation is compiled with the owned
blocks the borrow passes on (`bindOwn`, as for any binding), and the borrow returns its
continuation's owned positions. `CompileLStmt.lean`: the four kinds of borrows now give the
pair (`BorrowVal`: the statements of the arguments and of the borrow run to its words in
fresh locals, the last ones the words of the arguments; `borrow_pack`, `borrow_val`), the
old `borrow_case`/`borrow_finish` removed. `CompileLInPlace.lean`: `borrow_caseO` runs the
pair at the frame of the owned blocks the arguments do not read (`bound_frame`) and binds it
with `bindS_run`; `OutOK_borrow` (the setter's word is the array's local, its block owned,
the residual footprint empty), `borrowOut_cases`.

**Setters in place** (`setterInPlace`, `letValue`). `let a' := back v` with `back`'s local
`c0` holding an owned block covering its array (elements without blocks), `c0` read nowhere
else in `v` nor after: `v`, then its words stored at the index (`back`'s second local) into
the block, the value the block's offset, owning it. `setter_run`: the setter's
representation gives the array and the index, `exec_storeIn` the store, `Rep_set_array_in`
the updated array (the elements unchanged, the memory written within the block only), the
value's footprint the block; `letVal_case` splits on `letValue`, the binding through
`bindS_run` (the blocks passed on avoid the block: disjoint owned locals).

**Validation.** `Aeneas` builds, no `sorry`, the axioms unchanged. The L program of dalek
is byte-identical (218 of the 331 stores in place, 113 copies): its 12 setter stores are in
loop bodies (owned nowhere before G5), and the tuple patterns bring no other store an owned
block.
`Tests/L.lean`: `tuple_update` (a tuple pattern binds the owned block of a component, the
update after it in place), `borrow_set` and `borrow_set2` (stores through borrows into the
block of `[x; 4]`, no copy), `borrow_set_live` (the array read after: a copy).
`tests/lean` builds (4,068 jobs). `CompileLInPlace.lean` grows from 3,352 to 3,876 lines, `CompileLFoot.lean`
from 1,968 to 2,023, `CompileLStmt.lean` from 4,502 to 4,518.

**Lessons.** Splitting the borrow proof into the pair it binds and the continuation let the
ownership proof reuse the binding of `letStmt` (`bindS_run`) unchanged: the only new fact
the pair needed was where the words of its arguments go. A case analysis on a function
defined by a match on a dependent list of arguments goes through the arguments' and the
layout's constructors (`cases`, then `generalize` the layout) better than through `split`,
which generalizes the indices into heterogeneous equalities.

**Next.** G4 (calls: parameters consumed, results owned, `let (a, b) ← f x` through the
tuple patterns) and G5 (loop states owned across iterations, where the 12 setter stores of
dalek are).

### L.5d G4 Calls: the design (2026-12-12)

**Summaries.** Each instance has a summary (`Summ`): the parameters it consumes (by index,
arrays: blocks it may write, and return in its result) and the owned positions of its
result (`Out`). The compiler takes a table of them by instance name (`Summs`), a parameter
of `stmt` and `compileFn`; the crate theorem holds for any table the compiler accepts. The
callee contract (`CalleeOKR … sm impl`): from arguments whose consumed positions hold blocks
below the top, pairwise disjoint, avoided by the residual footprints of all the arguments
(`ArgsOwned`), the run writes below the initial top only in those blocks (`MemExtW`), its
result represents the model at the frame (`RepF fr`) and owns the positions of the summary,
in consumed or fresh blocks (`OutW`, `OutOK` with the provenance as a parameter).

**Stages.**
- *G4.1, owned results.* The out of a call is the callee's `owned`; `compileFn` checks the
  body's out covers its own summary; summaries computed callees first (the call graph,
  the recursive instances empty). Consumed parameters not yet (a summary with any is
  refused). Dalek: the 7 stores into call results.
- *G4.2, consumed parameters.* The body compiled with the consumed parameters' locals
  owned (the locals of the parameters are the argument words); at a call, the argument of
  a consumed parameter transferred when it is a variable whose local holds an owned block
  covering it, read by no other argument nor after the call, else copied into a fresh
  block; the other arguments at the frame of the transferred blocks (the arguments run one
  by one, each at its frame, `RunsTo.det`).
- *G4.3, the summaries on dalek.* A parameter consumed when its body stores into it in
  place or transfers it (the body compiled with it owned differs); measured on dalek.

### L.5d G4.1 Calls owning their results (2026-12-12)

**Summaries** (`CompileL.lean`). `Summ`: the consumed parameters (indices; none yet) and the
owned positions of the result. `stmt`, `branches` and `compileFn` take the table `summ`
(`Summs`, by instance name); the value of a crate call owns the positions of its callee's
summary (`callOut`, which refuses a callee consuming parameters), as does a global's;
`compileFn summ name` refuses a summary with consumed parameters and checks that the body's
owned positions cover the summary's (`outCovers`), returning them. `compileCrate` compiles
the instances once with empty summaries (the instances and the call graph), then again
callees first (a depth-first order of the call graph), each with the summaries of its
callees, its own set to its body's owned positions (the recursive instances keep empty
ones); the program is the second compilation.

**The contract** (`CompileLExpr.lean`, `CompileLFoot.lean`). `CalleeOKR … name sm impl`: from
arguments whose consumed positions (`consumedPos`: the words of the array parameters
consumed) are owned (`ArgsOwned`: blocks below the top, pairwise disjoint, avoided by the
residual footprint of the arguments' tuple), the run writes below the old top only in those
blocks, and the result owns the summary's positions (`OutW`: `OutOK` with the provenance as
a parameter, `OutOK own s₀ = OutW (OwnBlock own s₀) (top s₀.mem)`; `outP`, `OutW.sub`,
`OutW.weaken` moved here). `Stmt.callees … summ` states the contract at the summary of each
callee.

**Proofs.** `ExprRes.callR` gives the owned positions of the call's value in fresh blocks
(a callee consuming nothing: `ArgsOwned` is trivial, its write set empty); `StmtResO.ofRun`
takes a run with owned positions to the destination; the call and global cases use them.
`stmt_correctO`, the statement theorem of a body (no owned local) with its owned positions;
`fn_correct summ … name` concludes `CalleeOKR … (summ name)` (the covered positions,
`outP_of_covers`); `crate_correct` holds for any table. The modinv example and the tests
follow the new signatures.

**Validation.** `Aeneas` builds, no `sorry`, the axioms unchanged. Dalek: 224 of the 331 stores
in place (218 before), 107 copies (113), 261 allocations (267): in `FieldElement2625::reduce`,
`FieldElement51::to_bytes` and the four `MontgomeryPoint::to_edwards`, a store into the result
of a call, which its callee owns, is now in place. `Tests/L.lean`: a callee storing into its parameter by copy
(`arr_mk`, its result owning the copy, checked by `compileFn`; a larger summary refused)
and its caller updating the result in place with the summary, by copy without.
`tests/lean` builds (4,068 jobs), the modinv example with the new `fn_correct`.

**Next.** G4.2, the consumed parameters.

### L.5d G4.2 Consumed parameters (2026-12-12)

**The compiler** (`CompileL.lean`). A summary may consume parameters (by index): the arrays
of elements without blocks among them (`consumedArgs`: index, position of the parameter's
word in the arguments, `posOf`, and extent of its block), whose positions (`consumedPos`)
are owned in the body, the locals of the parameters being the words of the arguments
(`compileFn` compiles the body with them owned). At a call of a crate function, the
arguments are compiled as before, then each consumed one passed (`passArgs`): transferred
when it is a variable read once among the arguments, whose local holds an owned block
covering the extent, read by no other argument (`IExprs.fvsExcept`) nor after the call (it
is not live: the store-in-place rule of G3), else copied into a fresh block (`allocTo`,
`copyBlock`) whose offset replaces the argument. `callOut` no longer refuses consumption.

**The contract** (`CompileLExpr.lean`). `CalleeOKR … name sm impl`: from arguments whose
consumed positions are owned (`ArgsOwned` at `outP (consumedPos ls sm.consumed)`), the run
writes below the old top only into the consumed blocks (`MemExtW` at their `ownW`), and the
result owns the summary's positions in consumed or fresh blocks (`OutW (ownW …) (top m)`).

**Proofs** (`CompileLInPlace.lean`, `CompileLCrate.lean`). The arguments run one by one,
each at its frame (`exprs_mask`: those outside a mask `T` also at the frame `G` of the
transferred blocks, the run unique by `RunsTo.det`), so that the argument words of the
transferred blocks are owned and avoided by the residual footprints of the others; the
copies (`passArgs_eq`: `passArgs` is `copyArgs` of the arguments not transferred) run with
`copyArgs_run` (an invariant `CopyInv`: fresh blocks above the old top, pairwise disjoint,
with the words of the arguments), and the environment still holds at the extended memory
(`RepEnvF_copies`, `RepF_copy_block`). `ArgsOwned` of the arguments follows (the positions of
the consumed words, `RepEnvF_at`, `layoutAt_block_inv`); the callee's writes are in the
transferred blocks, which no live variable reads, or in the copies; its value owns the
positions of its summary (`crate_call_caseO`). `fn_correct` starts the body with the
consumed positions owned (`OwnInv` from `ArgsOwned`, the parameters' locals by `PosSub_at`)
and concludes `CalleeOKR` at the summary.

**Validation.** `Tests/L.lean`: `arr_mk` consuming its parameter stores into it in place;
a caller reading its array after the call copies it (the copy moves from the callee to the
caller), a caller whose array is dead after the call transfers it (no copy at all).
`Aeneas` builds, no `sorry`, the axioms unchanged; `tests/lean` builds (4,068 jobs). With
`compileCrate` still consuming nothing, dalek's program is unchanged.

### L.5d G4.3 The summaries on dalek (2026-12-12)

**Inference** (`CompileL.lean`, `compileCrate`). Callees first, each instance not recursive
tries its candidate parameters (the arrays of elements without blocks, `consumedArgs`), one
at a time: a parameter is consumed when the instance compiled with it consumed has fewer
block copies (`copiesIn`, static) and the instance and its direct callers together, each
compiled with the candidate summary (its owned positions computed with it), have no more.
The first version kept every parameter saving a copy in the body: on dalek 30 instances
consumed, but the consumption climbed the call chains (`FieldElement51::square` consumed its
`self` to transfer it to `square_limbs`), and callers reading their arrays after the calls
copied them at each call site, so 142 copies instead of 107 (the same at run time, more
code); the callers' copies in the cost fix it. `#deep_l` lists the consumed parameters as
comments of the text.

**Dalek.** 15 instances consume a parameter: `FieldElement51::reduce` and `to_bytes`,
`FieldElement2625::reduce_carry`, and 12 loop bodies with their loop states. Of the 32 call
sites of these, 19 transfer their block (the 8 calls of `to_bytes`, 10 of the 11 of
`reduce_carry`, `to_bytes` to `reduce`) and 13 copy (the 12 loop states, the loop functions
not owning their states, and one in `FieldElement2625::reduce`). 239 of the 331 stores in
place (224), 105 copies (107: 92 at stores, 13 at calls), 259 allocations (261); at run time
the transferring calls save the copies `reduce_carry` (two) and `reduce` did, and the loop
bodies copy at the call instead of in the body, once per iteration as before (G5, owning the
loop states across iterations, transfers them). `#deep_l` takes 7 min 15 s with the build
(6 min 25 s before). `Tests/L.lean`: `compileCrate` on `arr_mk` and a caller transferring
its array infers the summary (consumed `[0]`, owned `[(0, 4)]`) and the program runs with no
copy. `Aeneas` builds, no `sorry`, the axioms unchanged; `tests/lean` builds.

**Next.** G5, the loop states owned across iterations (the loop function transfers its state
to a body consuming it: the 12 copies at calls).

### L.5d G5 Loop states owning their blocks (2026-12-12)

**The compiler** (`CompileL.lean`). The state of a loop owns the positions of its initial
value moved out of variables the body does not read (`moveOut` at the owned locals of the
loop which the body's variables do not hold), restricted to those the body gives back owned
when it continues: a fixpoint (`iterOut`), each step compiling the body with the owned
locals of the state (`Own.bound` of the pattern at the state's positions) and dropping the
positions the payload of `continue` does not own (`cfCont`), checked (`outCovers`) on the
final compilation. The value of the loop owns what the payload of `break` owns (`cfBreak`).
For the branches of a loop body to agree (`outMerge`), a `ret` of `continue_ e` or
`break_ e` also owns the positions of the other payload, vacuously (`cfInactive`), and a
failing statement owns every position of its layout (`allOut`). The state is owned only
when moved (a copy at the entry, for a state the loop does not own, is a later step).

**Proofs** (`CompileLInPlace.lean`). `loop_runO`, by the partial correctness of `loopU`,
with an invariant on the state at each iteration: the memory written below the top of the
loop's entry only in the blocks of the loop's owned locals which the body does not read,
the locals below the state unchanged, the state represented and owning its positions in
those blocks or fresh ones. An iteration enters the body through `bind_cont` (the binding of
G3.2, at the owned locals the body does not read: their kept part is empty, the body gets
the state's blocks and nothing else), runs it (`StmtResO` at the owned locals of the
state), and after `continue` the new state owns its positions again (`OutW_cont`, the check,
the provenance given by `bind_cont`); after `break` the value owns those of the payload
(`OutW_done`). `loop_caseO`: the initial state (its owned positions by `move_ok`), the
loop, its value. `OutW.sub_at` (positions where the layout has no block are vacuous) gives
`OutW_cfInactive`; `StmtResO.out_of` adds them to the `ret` case. The loop proofs without
owned locals (`loop_case`, `loop_run` in `CompileLStmt.lean`) are replaced.

**Dalek.** The 12 copies of a loop state at the call of its loop body, one per iteration,
are gone: the loop functions now consume their array parameters (the summaries of G4.3: the
state, moved from the parameter, owns the block, and each iteration transfers it to the
body consuming it), and so do the outer loops and loop bodies of the nested loops of
`Scalar29`/`Scalar52::from_bytes(_wide)` and the two `add_assign`s, 37 instances with
consumed parameters (15). The two field-element `add`s copy their borrowed `self` once,
before the loop, instead of at every iteration. 95 copies (105: 92 at stores, 3 at calls),
249 allocations (259); the stores in place stay at 239 of 331, those of the loop bodies
having been in place since G4.3 (the copy was at the call). The other copies: arrays whose
elements have blocks (the lookup tables of points built in the loop bodies of `window`, the
batch compressions and inversions, Pippenger, the basepoint tables), which a summary does
not consume (G4.2: arrays of elements without blocks only); the 24 `vecPush`es (a copy by
design); and borrowed arrays which the semantics copies. The analysis of `#deep_l`
(`CompileLOwn.lean`) counts 306 in its loop configuration because it consumes those arrays
too (146 parameters) and counts a store in place when the copy moves to the callers.
`#deep_l` takes 7 min 16 s with the build.

**Tests.** `Tests/L.lean`: a loop function storing into its array state at every iteration
(`loop_fill`): consuming its parameter, the four stores in place and no copy; without, a
copy per iteration; `compileCrate` infers the consumption and the owned result.

**Validation.** `Aeneas` builds (3,656 jobs), no `sorry`, the axioms unchanged; `tests/lean`
builds (4,068 jobs); dalek: the same 1,197 of 1,582 functions, the text parses back.

**Next.** Consumed parameters of arrays whose elements have blocks (the lookup tables, most
of the remaining copies in loop bodies); a copy at the entry of a loop whose state is not
moved; then the rest of L.5 (recursion, 128-bit scalars, signed division), `DivOK`, L.6.

### L.5d G6 Consumed arrays of elements with blocks (2026-12-12)

**The compiler** (`CompileL.lean`). A summary may consume an array parameter of any element
(`consumedArgs` without the condition on the elements): the callee owns the block of the
array, the blocks of its elements stay shared (a store replaces an element in place, as G3
allows for an owned array of any element). At a call, the copy of an argument which is not
transferred copies the block of the array only (the elements shared); an argument whose
elements have blocks is transferred only when it is a variable whose local is the word passed
(`transferOK`, with `IExprs.varAt`): the representation of that variable, whose residual
footprint avoids the owned blocks, gives the blocks of its elements avoiding them; an array
of elements without blocks is transferred as before (`reduce(self.0)`, a projection).

**Proofs** (`CompileLInPlace.lean`). `RepF_copy_block` for any element: the copy represents
the array (the elements read in the unchanged memory), its elements' blocks avoid the frame
as the array's did. In the owned positions of the arguments (`ArgsOwned`, `crate_call_caseO`),
the residual footprint of a consumed argument is now the blocks of its elements: for a copy,
those of the original argument, below the old top (the copies are fresh) and avoiding the
transferred blocks (the arguments outside the transferred ones run at their frame,
`exprs_mask`); for a transferred variable, those in its residual footprint, avoiding every
owned block (`OwnInv`), the words unchanged since the entry (`heapWords_ext`, `fpW_extW`);
`varAt_spec` (the variable of an argument, its type, live), `layoutsAt_get` (moved from
`CompileLCrate.lean`).

**Dalek.** The loop bodies of the ten basepoint tables (`EdwardsBasepointTable*::create`),
which store points into a table of points their loop state owns, store in place: 85 copies
(95), 239 allocations (249), 57 instances with consumed parameters (37). The 40 loop bodies
of the `window` lookup tables still copy: each reads an element of the table before storing
into it (`let anp ← Array.index_usize points j`), and binding a value with blocks out of a
variable drops the variable's owned block (G3.2: the value may alias it), although an
element's blocks are those of the table's elements, which avoid its block: a rule for element
reads is the next step. The other copies are the 24 `vecPush`es, the scratch arrays of the
batch inversions, and borrowed arrays.

**Tests.** `Tests/L.lean`: a function storing an array into an array of arrays (`arr2_set`,
added to the test crate); `compileCrate` infers that it consumes the array of arrays, a
caller passing a copy it owns transfers it and the store is in place, a caller reading it
after copies its two words only.

**Validation.** `Aeneas` builds (3,656 jobs), no `sorry`, the axioms unchanged; `tests/lean`
builds (4,068 jobs); dalek: the same 1,197 of 1,582 functions, the text parses back.

**Next.** Two rules, each with a lemma on the code of a primitive, measured by prototypes
(proofs stubbed): (a) an element read keeps the array owned (binding `Array.index a i` drops
the owned locals of the variables it reads but `a`; the proof: the words of the element are
in the block of `a`, so its blocks are in the residual footprint of `a`). Alone it moves the
40 copies of the `window` loop bodies, one per iteration, to the `from` functions, one per
table (static count unchanged, 137 instances consuming), because the table `[identity; 8]`
does not own its block; (b) an array `repeat`ed from an element with blocks owns its fresh
block (the elements shared), removing those 40 copies.

### L.5d G6.2 Element reads and repeated arrays (2026-12-12)

**The compiler** (`CompileL.lean`). (a) A binding of an element read out of an array variable
(`let e ← Array.index a i`, `Stmt.elemOf`) keeps the owned block of `a`: the owned locals the
binding drops are those of the variables its value may alias (`aliasVars`: those it reads but
`a`). (b) A `let` of an array repeated from an element (`Array.repeat n x`) owns the fresh block
of the array whatever the element (`repeatOut`, when no other rule gives owned positions); the
blocks of the element are shared.

**Proofs** (`CompileLInPlace.lean`). Each rule is a lemma on the code of a primitive, by the
determinism of runs (`RunsTo.det`): the lemma builds the run of the compiled code with what the
statement theorem does not export, and compares it with the run at hand. (a) `elem_read_avoid`:
the words of the element are those at an index of the block of `a` (`exec_loadWords`, the model
giving the index in bounds), unchanged since the entry, so its blocks are in the residual
footprint of `a`, which avoids every owned block (`OwnInv`); `bound_kept_alias` passes the block
of `a` on in `bindStmt_case`; a statement bound by `letStmt` is no call (`aliasVars_not_result`).
(b) `allocBlock_fresh`, the run of `ExprRes.allocBlock` with the memory before the allocation
(the block at its top, at or above the top of the entry), and `repeat_owned`: the block owned,
fresh, the blocks of the element (in each chunk, `exec_storeChunks`) below it; `letVal_case`
takes these owned positions when the others are empty.

**Dalek.** The 40 loop bodies of the `window` lookup tables store in place (the read of the
table's element keeps the table owned), and the `from` functions transfer their tables
`[identity; 8]`, which own their blocks: 45 copies (85), 199 allocations (239), 137 instances
with consumed parameters (57); 289 of the 331 stores in place (42 copies at stores, 3 at calls).
The rest: the `vecPush`es of the batch functions (compress, to-Montgomery, Pippenger,
double-and-compress) and their scratch arrays, the batch inversions, and borrowed arrays which
the semantics copies.

**Tests.** `Tests/L.lean`: an element read then a store into the array (`elem_then_set`), in
place; `[r; 2]` owns its block, so the updates of `nested_update2`, `use_arr2_set` and
`elem_then_set` all store into it (their guards updated: no copy of `[r; 2]` any more).

**Validation.** `Aeneas` builds (3,656 jobs), no `sorry`, the axioms unchanged; `tests/lean`
builds (4,068 jobs); dalek: the same 1,197 of 1,582 functions, the text parses back.

### L.5 Signed division (2026-12-12)

**The compiler** (`CompileL.lean`). The signed division and remainder of a scalar of at most
64 bits (128-bit divisions stay refused) call the unsigned routines on the magnitudes and apply
the sign of the result, without branches: the sign mask of a word `0 - (a >> 63)`
(`sgnMask`), the magnitude `(a ^ m) - m` (`absE`), the routine on `|a|` and `|b|`, then the same
formula with the mask of the result's sign (`divSign`: the signs of `a` and `b` xored for the
quotient, the sign of `a` for the remainder), normalised to the width. The model is
`BitVec.sdiv`/`BitVec.srem` (failing on a zero divisor, and on `MIN / -1` for the quotient).

**Proofs.** `CompileLOps.lean`: the decomposition of `sdiv`/`srem` by the signs of the operands
over the unsigned operations on the magnitudes (`sdiv_abs`, `srem_abs`, by the definitions); per
width (`bv_decide`, the quotient abstracted): the magnitude of a sign-extended word is the zero
extension of the magnitude (`bv_abs_sext`), nonzero for a nonzero divisor (`bv_abs_ne`), and the
sign applied to the zero-extended magnitude of the result, normalised, is the sign extension of
the signed result (`bv_sdiv_word`, `bv_srem_word`); with `bv_udiv`/`bv_umod`, the words of the
checked signed division and remainder (`scalarWord_sdiv`, `scalarWord_srem`). `CompileLStmt.lean`:
`StmtRes.divcallS`, the call of the routine on the magnitudes and the value with its sign, and
the signed branches of `scalarBinop_case`.

**Validation.** `Tests/L.lean`: the first division guards (unsigned and signed, the four signs,
the extremes of `i8` and `i64`). `Aeneas` builds, no `sorry`, the axioms unchanged; `tests/lean`
builds; dalek is unchanged (it has no signed division).

### L.5 Recursion: the design (2026-12-12, proposed; revised and done for self-recursion, see below)

**Where it stands.** `compileCrate` compiles recursive instances (L calls them directly) but
the crate theorem leaves them out: `crate_correct` discharges the callees of an instance from
the contracts of the instances before it. Dalek has none; the test crate has three
(`list_nth`, `list_nth_mut`, `i32_id`), all `partial_fixpoint` models.

**Why it is not local.** The theorem is in the total direction (the model returns, so the
machine returns), which for a `partial_fixpoint` model `f = fix F` needs its fixpoint
induction: from the contract of an approximant `g`, the contract of `F g`. The compiled body
refines `body.execU`, whose recursive call is the model `f` itself (`FunRef.impl`), not `g`:
the semantics of crate calls must be a parameter. That reaches every level which reads it:
`Expr.denote` (`Basic.lean`), the compilation to the IR and its theorem (`compile_execU`),
`Stmt.execU` (`Unchecked.lean`) and the L proofs (about 140 uses of `execU`, every call case),
and the denotation theorems of the recursive functions, which must state `F g =
body.denote[f ↦ g]` (for a group of mutually recursive functions, of the tuple).

**Steps.** (R1) An interpretation of the crate calls, `ι`, in the semantics of the deep terms,
the IR and the unchecked IR, the current one its instance; the compilation theorems for any
`ι`. (R2) The L statement theorem for any `ι`, the callee contracts stated at `ι`. (R3) The
fixpoint characterisation of a recursive group (from `partial_fixpoint`'s
`fixpoint_induct`, an obligation on the denotation theorems the printer emits) and
`crate_correct` over groups: a group's contracts by fixpoint induction, each step the statement
theorem at `ι[group ↦ g]`. (R4) The `-deep` printer's denotation theorems for recursive
functions. A partial-direction theorem (the machine returns, so the model agrees, by induction
on fuel) would avoid R3 but not compose with the total contracts of the rest. Estimate: R1-R2
a week (mechanical, wide), R3-R4 a week.

### L.5 Recursion: self-recursive instances, R1 to R4 (2026-12-12)

**The approach**, revised from the design above: no interpretation threaded through the
semantics. A term depends only on the signatures of the crate's functions: `FunSigs F N`
(`Basic.lean`) holds them, and the types of the terms (`Expr`, `IExpr`, `Stmt`, …) and the
functions on them that read no implementation (`compile`, `compileFn`, `Stmt.calls`,
`Stmt.std`) take it; the semantics (`Expr.denote`, `Stmt.exec`, `Stmt.execU`) and the callee
contracts (`Stmt.callees`, `callImplR`) take the table `FunNames F N`, from which the
instance `FunNames.toFunSigs` derives the signatures. A term then reads unchanged,
definitionally, under `FunNames.override inst f₀ g` (the same signatures, the implementation
of `f₀` replaced by `g`), and every theorem stated for any table (`compile_correct`,
`stmt_correctO`, `fn_correct`) holds under the override with its proof unchanged.

(R1) The split (`Basic`, `IR`, `Compile`, `CompileL`, `CPrint`, `CDriver`; `Stmt.std` and
`IExpr.std` moved to sections on `FunSigs`); no proof changed. (R2) Nothing left: the
statement theorem was already for any table. (R3) `CompileLRec.lean`: `FunNames.override`
(`impl_override_self`, `impl_override_ne`; `callImplR_override_ne`, `callImpl_override_ne`: a
call to another function reads the same); `admissible_post`, the postconditions of a function
in `Result` are admissible (`Result.csup_ok_mem`); `CalleeRun`/`CalleeOKR_iff`, the contract
at its layouts (`compileFn_layouts`); `Inst.recOK`, a self-recursive instance (its recursive
calls at `targs`, `cargs`; its callees correct under every approximant whose recursive calls
are; fixpoint induction at the instance; the denotation theorem); `rec_inst_correct`, by
fixpoint induction on "each result has a run", each step `fn_correct` under the override;
`crate_correct_rec`, a crate whose instances are each non-recursive (`crate_correct`) or
self-recursive. (R4) `Tests/LRec.lean`: `i32_id_correct`, end to end, for any program holding
the compiled function: the IR by `rfl`, the compilation of the function by `decide`, the
callees by `simp`, the fixpoint induction from `i32_id.fixpoint_induct` with
`admissible_post`, each step closed by `deep_rfl` (the step's goal is the term read under the
approximant against the functional of the motive, which is never restated), the model from
`i32_id.deep_eq`. `Tests.lean` is now `@[expose]`, so that the deep terms unfold in other
modules.

**Left out.** Mutually recursive groups (an override of several functions, a fixpoint of
their tuple). The printer emitting these proofs: the script is uniform (the callees by `simp`
with `callImplR_override_ne`, the induction by `fixpoint_induct`, `admissible_post`,
`deep_rfl`), but it waits for the emission of the crate theorem, which the non-recursive
instances do not have either. Recursion over recursive types (`list_nth`) does not reach L,
which has no layout for them. Dalek has no recursive function.

**Validation.** `Aeneas` builds, no `sorry`; the axioms of `crate_correct_rec` and
`i32_id_correct` are those of `crate_correct`; `tests/lean` builds; dalek builds and its L
output is unchanged (1,197/1,582).

### L.5 The division routines (2026-12-12)

**What was assumed.** The statement theorem assumed the routines `__udiv64` and `__urem64`
(`DivOK`: on a nonzero divisor, some fuel runs them to the quotient, the remainder, the
memory unchanged). They are emitted with every program (`udiv`, `urem` in `CompileL.lean`):
binary long division, 64 steps, each bringing the next bit of the dividend down into the
remainder (`r := (r << 1) | ((a >> i) & 1)`), then subtracting the divisor when it fits (the
quotient gains that bit).

**Proofs** (`CompileLDiv.lean`, no `bv_decide`: the axioms are the standard three). After
`64 - j` steps the remainder and the quotient are those of the top bits `a / 2^j`; the
remainder is below `2^63` before each step, so doubling it does not overflow (`top_bits`). A
step in `Nat` (`divmod_step`: from the quotient and remainder of `x`, those of `2x + c`), its
words (`remBit_toNat`, `rem_step`, `quot_step`), the loops by induction on the bits left
(`urem_loop`, `udiv_loop`, with `exec_while_done` for the exit), the runs (`udiv_run`,
`urem_run`), and `DivIn.divOK`: a program holding the two routines (`DivIn`, a lookup fact
like `AllocOK`) satisfies `DivOK`; `DivIn.append`, the program `compileCrate` builds holds
them when no function before them has their names. `Tests/LRec.lean`'s `i32_id_correct` now
assumes `DivIn` instead of `DivOK`.

**Validation.** `Aeneas` builds, no `sorry`; `DivIn.divOK` and `DivIn.append` depend on the
standard axioms only, the axioms of the recursion theorems are unchanged; `tests/lean` builds;
dalek builds and its L output is unchanged.

### L.5 `step_by` on ranges (2026-12-12)

**The compiler** (`CompileL.lean`). `(a..b).step_by(k)` on `usize` (`rangeStepByUsize`) is
the words of the range and the step (the model fails on a zero step); `next`
(`stepByRangeNextUsize`) tests the bounds, then yields the tag, the element, the new start,
the end and the step through fresh locals, as `next` on a range. The new start of the model
is `min(s + 1 + (k - 1), e)` (`next` on the range, then `skipN` of `k - 1` elements, none on
a zero step); it is computed without overflow as `(s + 1) + min(k - [0 < k], e - (s + 1))`,
the minimum branch-free (`minE`: `b ^ ((a ^ b) & -(a < b))`, `stepStart`).

**Proofs** (no `bv_decide`). `CompileLPrim.lean`: `skipN_range` (skipping `n` elements of a
range moves its start by `n`, at most to the end, by induction), `stepBy_next_ok` (the
returning runs of `next`), `step_by_ok`, `Rep_stepBy_range_usize` (three words), `minW_eq`
(the branch-free minimum, by the `UInt64` bitwise lemmas), `pval_stepStart`.
`CompileLStmt.lean`: the cases `rangeStepByUsize` and `stepByRangeNextUsize` of `prim_case`,
as `rangeRevUsize` and `rangeNextUsize`.

**Validation.** `Tests/L.lean`: `range_step_by` and `step_by_next` compile and run (a zero
step, the start reaching the end, `s + k` overflowing a word). `Aeneas` builds, no `sorry`,
the axioms of the crate theorems unchanged; `tests/lean` builds. Dalek: 1,207/1,582 (the 10
`mul_base` functions of the basepoint tables; their loop bodies stay out, at an external
call), the 1,200 functions compiled before unchanged byte for byte.

**Next.** The opaque `subtle::Choice` (85 functions): Charon gives it as opaque (its layout,
not its field), and dalek defines it by hand as `Std.U8` (a single-field tuple struct, which
Aeneas translates to an alias of the field). Given the shape `struct Choice(u8)` (one variant,
one `u8` field, the eliminator applying the alternative to the value itself), the compiler
and its proofs need no change; where the shape comes from is open (a printer option, the
translation of the type by Charon, or the user's definition read at elaboration time).

### L.5 Recursion: mutually recursive groups (2026-12-12)

**Proofs** (`CompileLRec.lean`). `FunNames.overrideBy inst grp g`: the implementations of the
functions of a group `grp` replaced by approximants `g`, the signatures kept (so the terms read
the same, as for `override`); `impl_overrideBy_out`, `callImplR_overrideBy_out`,
`callImpl_overrideBy_out` (a function outside the group is the same). `RecMember`: an
instance, its function and the arguments of the calls to it within the group, its models
(`model`, `modelBy` under the approximants). `GroupOK`: the hypotheses of `Inst.recOK` for all
the members at once (the callees under every approximants whose calls within the group are
correct; fixpoint induction at the group, the property indexed by the member; the
denotation theorems). `group_correct`: by fixpoint induction on "each result has a run, at
the layouts of the member" (stated for every layout, so no choice of layouts per member), each
step `fn_correct` of a member under the override of the whole group. `crate_correct_rec`
gains a third justification: the instance belongs to a group satisfying `GroupOK`.

**Test.** The test crate gains `is_even` and `is_odd` (a `mutual` block of `partial_fixpoint`,
their deep terms and denotation theorems; `Tests/L.lean` runs them). `Tests/LRec.lean`:
`parity_correct`, both functions correct in any program holding them. The fixpoint
induction of a `mutual` block has one motive per function and a step per function assuming
only the functions its body calls: the group step is applied with the other function read as
an approximant which never returns (`.fail`), whose postcondition holds vacuously
(`parityImpl`); each step is closed by `deep_rfl`.

**Validation.** `Aeneas` builds, no `sorry`; the axioms of `group_correct`, `parity_correct`
and `crate_correct_rec` are those of `crate_correct`; `tests/lean` builds; dalek builds, its L
output unchanged (1,207/1,582).

**L.5 is complete**: in-place stores (L.5a to L.5d G6), recursion (self and mutual), 128-bit
scalars (L.4d), signed division, the division routines proved, `step_by`. Left on dalek's L
side: `subtle::Choice` (85, deferred: where its shape comes from), `RangeInclusive`,
`core::result::Result` and `slice::IterMut` (9, opaque to the printer), closures as
parameters (6).

### L.6 The crate theorem, instantiated; the x64 step (2026-12-14)

**Definitions of any type** (`CompileLCrate.lean`, `CompileLRec.lean`). The function theorem
holds of a term of any type: `fn_correctV`, on the specification `CalleeOKV` (on the value of
the model: the value of a `Result` which returns, the value itself otherwise), `fn_correct`
its case on `Result` (`CalleeOKV` is `CalleeOKR` there, by definition); `CalleeOKV.pure`, the
specification of a pure callee (`CalleeOK`) for a global or a pure function consuming nothing
(the call sites of a global read it so). `crate_correct_rec` now takes `DefInst`s (functions
and globals of any type; `Inst.toDef` for an instance in `Result`), with the three
justifications (callees earlier, self-recursion, a group).

**The checks** (`CompileLAuto.lean`). `DefInst.fd?` (the compiled function), `defsProg` (the
compiled functions of the definitions, then the routines), `defsProg_lookup`,
`defsProg_divIn`, `defsProg_allocOK` (the names distinct, none a routine's), `DefOK.of_check`
(the IR, its standard comparisons, the compilation succeeding, the lookup, the layout),
`CalleeOKV.congr`, `CalleeOK.congr`, `CalleeOKV.toR`. The tactics: `l_site ih` (one call site:
the callee is the definition whose name has the same constructor, `ctorName`, compared
syntactically; its specification moved to the call site's model by its denotation theorem
`foo.deep_eq` for the term `foo.deep`, through `CalleeOKV.toR` or `CalleeOKV.pure` by the
head of the goal), `l_callees ih` (one definition: its IR by `rfl`, its callees unfolded),
`l_defs_ok hlook hcomp` and `l_crate_callees` (all the definitions). Lessons: in a quotation,
`obtain rfl` names a hypothesis `rfl✝` (use `subst`), and the lemmas of `simp only` need
`mkIdent`; `trivial` on a specification tries `decide` and blows the heartbeats; `refine ⟨?_,
?_⟩` unfolds a definition to an `∃` (use `apply And.intro`); `IExpr.denote` of a global needs
`simp only [IExpr.denote]` before `exact` (the elaborator does not unfold it).

**The driver** (`LDriver.lean`). `#deep_l_theorem crate`: the closed definitions compiled to L
and not recursive (from `compileCrate`, the others and their callers reported), callees first
(from the constructors of the crate's enumerations each deep term uses), and in the crate's
namespace `lDefs`, `lSumm` (the summaries `compileCrate` infers; `consumed := []` literally
when no definition consumes, so that a pure callee consumes nothing by `rfl`), `lProg`,
`l_correct_of`, `l_compiled`, `l_names`, `l_correct`. The functions' `DecidableEq` (the
recursion of the crate theorem overrides them) is derived when missing.

**What is evaluated by the compiled code.** `l_compiled` (each definition compiles) and
`l_names` (the names distinct) are `native_decide`: the kernel evaluates the compilation of a
small function but the six of modinv together reach 21 GB and are killed (the loop body
alone about a minute), and the elaborator's `rfl` on `compileFn` is killed too; the names,
built from the derived `Repr` (`ctorName` through `reprStr`, `Format.pretty`,
`String.splitOn`), reduce neither in the kernel nor in the elaborator. `l_correct_of`
depends only on the axioms of the compiler's theorems (those of `crate_correct`); `l_correct`
adds the two `native_decide` axioms. A table of names given by the crate (literal strings per
constructor) would make the names reduce.

**Tests.** `tests/lean/Modinv/ExampleL.lean`: `#deep_l_theorem modinv` (6 definitions: `P`,
`mul_mod`, the loop body and the loop, `pow_mod`, `inv_mod`, in about 5 s) and `inv_mod_l`,
`inv_mod_l_correct` without hypotheses but the platform; a guard that `lProg` has the
functions of `compileCrate`'s program at every name. `Aeneas/Deep/Tests/LCrate.lean`: the
test crate (`mul2_add1`, the loop body and the loop of `sum`; `i32_id`, `is_even`, `is_odd`
left out as recursive).

**The x64 step** (`tests/lean/Modinv/L/run.sh`, `harness.c`). The samples of modinv (the
values of `Example.lean`, as `C/harness.c` checks): the program `#deep_l` prints with a `main`
calling the function on constants, run by con-agua's interpreter (`e2e-l run`: 8/8), compiled
to x86-64 by con-agua's verified compiler (`e2e-l asm`, the assembly checked by
`clang --target=x86_64-unknown-linux-gnu`: x86-64 ELF objects), and the executables (the
entry `ca_start` with a lazily reserved region of 2^36 bytes, the verdict `ok R`) built and
run on x86-64 Linux (natively, or `RUNNER=docker` in a linux/amd64 container); on this
machine (arm64 macOS, no Docker daemon) the runs are skipped.

**Validation.** `Aeneas` builds, no `sorry`; the axioms as above; `tests/lean` builds; dalek
builds, its L output unchanged.

**Next.** The x86-64 runs of `Modinv/L/run.sh` on an x86-64 Linux machine (natively: `E2E_L=…
sh Modinv/L/run.sh`); the same for the test crate and dalek's functions; a table of names given
by the crate, so that the name checks reduce in the kernel; `#deep_l_theorem` for the
recursive definitions (their groups) and the generic instances.

### Dalek: the main repository (2026-12-14)

The trial (`build/dalek-trial/`) now runs on the main repository,
https://github.com/dalek-cryptography/curve25519-dalek (cloned in
`build/dalek-trial/curve25519-dalek`, at `0040d7b0`), which holds the Lean project
(`curve25519-dalek/lean`: the translation, `ForHumans`, `Proofs`) since its `Add verification
(#927)`; the checkout of the fork (`curve25519-dalek-fork`) is deleted. The repository pins the Aeneas
this branch is based on (`nightly-2026.11.10-0d21a9e`) and the same toolchain; the local
change is the `require` of the development Aeneas in its `lakefile.lean` and manifest.

**What changed with the repository.** The translation script (`translate.sh` replicates
`lean/scripts/aeneas-translate.sh` with the local charon and aeneas, adding `-deep`): the
patches moved to `lean/translation-patches`; the four configurations are named `64bit-tables`,
`64bit-notables`, `32bit-tables`, `32bit-notables` (they were `x86_64-tables`, …,
`i686-no-tables`), which renames the items; charon starts from the crate and excludes the
`Debug`, `Hash` and derived `Eq` impls; the external declarations are imported from
`ForHumans.Specs.External.Subtle.Types` and `Proofs.External.Alloc` (the `…External` modules
are gone). The regenerated `Types.lean` and `Funs.lean` are the committed ones, byte for byte
(the local Aeneas is the pinned one on the shallow side); `Deep.lean` is added. The Rust
gained the RFC 8032 and NIST point validations (`decompress_rfc8032`,
`decompress_nist_full`) and `p_times`/`P_LIMBS` for the constants of the 64-bit field.

**Numbers** (`pipeline.sh U1`; the fork's last in parentheses). 1,926 deep terms (1,912),
built in 197 s; 1,349 compile to the IR (1,347); C: 1,284/1,596 instances (1,282/1,582),
22,417 lines, compiled by `cc -Wall` without a warning, 9 ownership refusals (9); L:
1,209/1,596 (1,207/1,582): of the 1,210 functions of the fork's program (with the routines),
1,207 are identical once the configurations are renamed, 3 changed with the Rust (`SIXTEEN_P`,
now computed by `p_times`, and the two closures of the 64-bit field which read it), 2 are new
(`p_times`, `P_LIMBS`); the 12 new instances which do not compile are the two validations and a closure,
in the four configurations, at leaves of the front end. Of the 387 others: 287 do not
compile to the IR, 85 use `subtle::Choice`, 9 other types with no layout, 6 take closures.
The stores in place are unchanged (306/331 by the analysis). The outputs are kept as
`l/dalek-U1.l` and `c/dalek-U1.c` to compare later runs with (`build/dalek-trial/README.md`).

Not done: building the repository's `ForHumans` and `Proofs` against the development Aeneas
(the trial builds `Curve25519Dalek.Deep` and what it imports).

### External code from its Lean models: `subtle` (2026-12-14)

**The problem.** The largest blockers left on dalek were `subtle`: the opaque type `Choice`
(85 functions with no layout in L), and the leaves `Into::into` (32, all conversions between
`Choice`, `u8` and `bool`), `conditional_negate` (22), dalek's `is_identity` (12),
`conditional_swap` (4). The printer knows these by name: Charon gives `subtle::Choice` as
opaque, and a call to a function with trait clauses is a shallow leaf. The Lean side knows
more: the repository defines `subtle.Choice` as `U8`, the default methods and the blanket
implementations are Lean definitions (the user's faithful bodies, the library's
`core.convert.IntoFrom.into`, the generated `is_identity`), and the trait instances are
structure values. So the generated file reads them when it is elaborated.

**The elaborators** (`Aeneas/Deep/Model.lean`), untrusted: the denotation theorem of each
function, checked by the kernel, covers what they produce. `deep_model_ty% T fallback`: the
descriptor of the Lean model `T` when it is a definition of a scalar or boolean type,
`fallback` otherwise. `deep_unfold% tag ty f [args]`: the shallow function `f` (`fun x y => g
inst x y`) is unfolded (`headNorm`: β, `let`, the projections of the structure values the
instances are, the definitions, up to the monadic operations and the functions of the closed
world, `closedFun?`: the constructor of `FunName` named after the constant, relative to some
enclosing namespace, whose entry in the table is checked to be the constant) and reified
(`reifyM`: `bind`, `ok`, calls of the closed world; `reifyPure`: variables and tuples); the
deep arguments must be variables or literals (substituted, shifted under the binders); on any
failure, the leaf as before.

**The printer** (`ExtractDeep.ml`). An opaque type of the crate without parameters
(`type_has_model_ty`) has a descriptor constant `TypeName.T.ty` defined with
`deep_model_ty%`, used at every occurrence. A call to a function not in the closed world whose
trait arguments are all instances is printed through `deep_unfold%` (`at_trait_instances`,
`extract_deep_eta_leaf ~unfold`).

**The opaque functions.** The 17 scalar operations of `subtle` dalek calls (the operators and
conversions of `Choice`, `ct_eq` on `u8`/`u16`, `conditional_select`/`assign`/`swap` on
`u8`/`u32`/`u64`) are opaque constants with contracts in the repository: no definition to
translate. `build/dalek-trial/SubtleModels.lean` (copied into the clone by `pipeline.sh`)
gives each a Lean model, branch-free (`conditional_select a b c` is `a ^ (m & (a ^ b))` with
`m = c * MAX`, which does not overflow on a valid choice; `ct_eq` is the comparison cast to
`u8`), its deep term (named `f.deep`, so the drivers take it as the body of `f`), `model_eq`
(by `deep_rfl`), the check that it has the signature of the table (`rfl`), `model_spec` (the
model meets the contract; the mask identities by `bv_tac`), and the assumption
`subtle.Models` (each opaque function is its model) from which the repository's 16
contracts on these functions are derived (`subtle.Models.*_contract`, stated on the
repository's own `…Contract` definitions).

**Numbers** (dalek, `pipeline.sh S4 --translate`; before in parentheses). IR: 1,415/1,926 terms
of the crate compile (1,349), and the 17 models. C: 1,371/1,613 functions (1,284/1,596),
24,481 lines, no warning, 5 ownership refusals (9). L: 1,376/1,613 (1,209/1,596): 1,211 of the
1,212 functions of the last run are identical (`FieldElement51::to_bytes` now copies its
argument before `reduce`: with more compiled callers the summaries do not make it consume its
parameter), 150 functions of the crate are new, and the 17 models, none with a branch. Of the
237 others: 221 do not compile to the IR, 10 use types with no layout, 6 take closures.
Stores in place: 358/391 by the analysis (306/331).

**Tests.** `Aeneas/Deep/Tests/Model.lean` (the descriptor of a model, of a structure, of an
unknown name; a generic function through a default method unfolded to three calls, with the
exact term; an opaque function and a body with a scalar operation left as leaves).
`tests/src/deep-models.rs` (new, Lean only): a provided method and a generic function at an
instance unfold and compile, a body with an `if` stays a leaf. The regenerated tests
(`Closures`, `Scalars`, `Traits`: the calls at instances now through `deep_unfold%`) compile
the same terms as before.

**Left.** `ct_eq` on slices (7 leaves, and the `ct_eq` of the field elements, points and
scalars which call it), `conditional_select` on arrays and `CtOption` (an opaque generic
function has no definition to unfold: it needs an entry of the closed world per instance,
and a model with a loop); the generic functions of the crate with loops or matches
(`LookupTable::select`, 72 leaves) and the clause methods of the iterators; the reifier
handles calls, `bind`, `ok`, variables and tuples only (no scalar operation, so
`u64::from(u32)` stays a leaf). The local ocamlformat (0.29) is not the project's (0.27):
`ExtractDeep.ml` is formatted by hand.


### External code from its Lean models: instances, structures, loops (2026-12-14)

The three items left by the previous entry: `ct_eq` on slices, `conditional_select` on arrays,
`CtOption`.

**Functions without a body at trait instances.** `subtle`'s `ct_eq` on `[T]` and
`conditional_select` on `[T; N]` are generic with a trait clause, and opaque constants in the
repository: not in the closed world (the clauses are not described), nothing for
`deep_unfold%` to unfold, so their calls were leaves. The printer now gives the closed world
one function per *instance* of such a function: a callee without a body, not builtin, with
trait clauses, called with all its arguments at closed types and at trait implementations
without arguments (`register_instance`, a pass over the bodies before the enumeration is
printed). The constructor is `FunName.f__TYPES__IMPLS`
(`Slice_Insts_SubtleConstantTimeEq_ct_eq__u8__U8_Insts_SubtleConstantTimeEq`,
`Array_Insts_SubtleConditionallySelectable_conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable`),
its entry `⟨⟨inputs, output⟩, fun _ => fun (x : T₁) … => (f inst x … : T)⟩` at the instantiated
signature, and the call site passes the constructor to `deep_unfold%` as a last argument:
when the definition does not unfold, the elaborator produces the call of this function
(`funEntry?` reads its signature off the table) in place of the leaf. An instance of a
function which does unfold (`conditional_negate` at a field element) also gets an entry,
which no term calls.

**External structures.** `CtOption<T>` is opaque for Charon and a Lean structure in the
repository (`value : T`, `is_some : subtle.Choice`). For every opaque type of the crate's
enumeration the printer writes the entries of `TypeNames` and the instances as elaborators
(`type_has_model_variants`): `deep_model_variants% T`, `deep_model_elim% T` and the command
`deep_model_instances% TypeName (.crate TypeName.T) T` (`Model.lean`, `modelVariants?`). When
the Lean model is an inductive type without indices, not recursive, with type parameters and
fields which are parameters, scalars or booleans (up to definitions: `subtle.Choice`), they
produce what the printer writes for a type of the crate (`[[.var 0, .scalar (.u .U8)]]`,
`some (fun x alts => T.casesOn x alts.1)`, the `ElimFn`/`CtorFn`/`ProjFn` instances);
otherwise `[]`, `none` and no instance, the opaque type as before. The laws of the table and
of the instances (`elim_some`, `elim_map`, `elim_canon`, `elim_ctor`, `proj_elim`) are proved
by their default proofs, as for a generated type: a wrong description would not typecheck.

**The models** (`build/dalek-trial/SubtleModels.lean`, now 20). `ct_eq` on `[u8]`: the lengths
(public) are compared, then a loop reads every byte and accumulates the comparisons,
`x &= (a[i] == b[i]) as u8`. `conditional_select` on `[u8; 32]`: the mask of the choice, then
a loop storing `a[i] ^ (m & (a[i] ^ b[i]))`; the initial state of the loop is a tuple of
variables, which is what the compiler asks for to own the array across the iterations
(`init.isMove`, L.5d G5: with the literal `0` in the tuple the loop copied the array at each
iteration). `CtOption::new`, generic: the constructor of the structure. Each with `model_eq`
(`deep_rfl`, the loops inline in the terms), the signature check against the table, and
`model_spec`: the two loops by `loop.spec_decr_nat` (the invariants: the accumulator is `1`
exactly when the bytes read agree; the bytes written are those of the selected array). The
contracts of the repository for the two generic functions quantify over the instance; what
follows from `subtle.Models` (extended: each of the two is its model at the instance the crate
calls) is the contract at that instance (`subtle.Models.slice_u8_ct_eq_spec`,
`array_u8_32_conditional_select_spec`), and the contract of `CtOption::new` as stated
(`ctOption_new_contract`).

**Numbers** (dalek, `pipeline.sh S6`; the previous run in parentheses). IR: 1,431/1,926 terms
of the crate compile (1,415), and the 20 models. C: 1,391/1,616 functions (1,371/1,613),
24,799 lines, no warning, 5 ownership refusals. L: 1,396/1,616 (1,376/1,613): every function
of the last run is identical, and 20 are new, the 3 models (`CtOption::new` at `Scalar`) and
17 functions of the crate: `ct_eq` on the field elements of both backends, on the scalars, on
the compressed Edwards and Ristretto points, `is_zero`, `Scalar::from_canonical_bytes`,
`MontgomeryPoint::conditional_select`, and, in the four configurations, the Montgomery ladder
(`&MontgomeryPoint * &Scalar`) and `decompress_nist_full`. Of the 220 others: 205 do not
compile to the IR, 9 use types with no layout, 6 take closures. The calls of `zeroize` on
`bool` and on `IterMut` are calls of instance functions too (without a model: 4 leaves less).

**Tests.** `Aeneas/Deep/Tests/Model.lean`: a closed world written as the printer writes it,
with an external structure (`[[.var 0, u8]]`, through the definition `Choice`), an external
enumeration (`[[.var 0], [.var 1, .bool]]`), an axiom and a structure with a field of
another type (both opaque: `[]`, no eliminator); the call of an instance function (the exact
term, its denotation theorem, it compiles); a model building the structure and a projection,
with their denotations by `rfl`; the layout of the structure at an instance (2 words) and
none for the opaque type. `tests/src/deep-models.rs`: an opaque function with a trait clause
called at `u32` (one instance function, called three times) and an opaque type (an axiom in
the generated file: the elaborators leave it opaque). The other 16 deep tests regenerate
unchanged.

**Left.** An instance function is created for the callees without a body only: a generic
function of the crate which does not unfold (a loop, a match: `LookupTable::select`, 34
leaves) still is a leaf, and would need its body instantiated, not only its signature. The
described fields of a model are parameters, scalars and booleans: no array, no other type of
the crate (the layout of `core::result::Result`, `RangeInclusive` and `IterMut`, builtin types
with a Lean model, could come the same way). `MontgomeryPoint::ct_eq` goes through
`<[u8; 32] as Deref>::deref` (`@getTarget`), not through the slice instance.

### M.1 to M.3 The memory semantics of the views and its simulation (2026-12-14)

Phase M for the C printer (§7b), after M.0: a heap semantics of the IR which stores in place
through the views, as the printed C does, and the theorem that the functional semantics
simulates it on the bodies which pass an ownership discipline. Four files,
`Aeneas/Deep/Mem.lean` (M.1), `MemExec.lean` (M.2), `MemOwn.lean` and `MemCorrect.lean` (M.3),
4,200 lines, no `sorry`, and the tests `Tests/Mem.lean`; `Mem.execM_of_execU` and `Mem.fnM_ok`
depend on `propext`, `Classical.choice` and `Quot.sound`.

**The design, and what changed from §7b.** §7b planned a generic memory value for every type
(`MemVal`: a tag and fields for the ADTs, converted through `ElimFn`/`CtorFn` with two more
laws) and a typed `Ty.denoteM`. What is implemented is smaller, because the C holds everything
but the views *by value*:

- **Flat by default.** A memory value (`MVal`) is the value of the model itself (`val x`,
  carrying its Lean type) unless it is a view: `view ℓ off len` (a slice), `vec ℓ len cap`,
  `iter ℓ off len i` (a slice iterator), `setter c i` (the backward function of the borrow of
  an element of a slice or a vector), `ref ℓ` (a *variable* of array type: a C local, which
  `arrayToSlice` views), and `pair`/`cont`/`done` for the tuples and `ControlFlow`s which hold
  those. A structure, an array held by value, a scalar are `val`: no representation of the
  ADTs is needed, and the eliminators of the closed world are used as they are.
- **The heap** is a list of cells, each a buffer of values of the model of one type (the
  storage of a vector, of an array variable, of a temporary); a freed cell is `none`.
- **Read-back is a function**, `ofM h τ m : Option (τ.denote σ)`, by recursion on the
  descriptor: a `val` reads back to itself at any type, a view reads its cell. `toM` is its
  section. So the memory semantics of an operation which neither makes a view nor stores is
  *the operation of the model on the read-back values*, and the simulation of those is by
  construction (`ofM_toM`).
- **Types are tested, not indexed.** A cell and a `val` carry their Lean type, and a reader
  tests the equality with the type it expects (`castTo`, classical). So `MVal` and `Heap` do
  not depend on the type environment: a memory value crosses a call to an instance as it is.
  The price: `execM` is not executable, and the memory values live in `Type 1` (a `switch`
  therefore eliminates into a small type naming the variant and its fields, `tagAlts`, and
  runs the branch after).

What the model does not represent is a view inside a value held by value (a structure with a
slice field, a slice of slices, a type parameter instantiated with a slice): such a value is
its functional value, a snapshot. The theorem holds on them; the *printer* must refuse these
types for its C to be the model (M.4/M.5).

**M.2 `Stmt.execM`** (`MemExec.lean`). The unchecked semantics with: variables of array type
bound to a new cell and read by copy; `arrayToSlice`/`into_iter` on an array variable as views
of its cell, on another array as views of a temporary cell; the slice iterators as a view and
an index; `sliceUpdate` and the application of the setter of a slice or vector borrow as
stores in place, their value the view; `vecPush` in place below the capacity, into a new cell
(the old one freed) at it; `as_mut_slice` as a view of a new cell holding a copy, with the
function writing a slice back held by value; the calls to the crate through a table of
memory implementations (`Impl`), the views passed as they are. A primitive on a container
held by value falls back to the primitive of the model (`primM`, `borrowM` return `none`).
`fnM I s` is the memory implementation of the function of body `s`: the parameters bound to
the arguments (one of array type to a cell of the callee holding a copy), then the body.

**M.3 The discipline** (`MemOwn.lean`, `ownStmt`/`ownFn`). M.0's `Own.check` is a `partial`
function in a state monad: nothing can be proved about it. The proved one is a total, pure
function by structural recursion, with the same idea (roots, a store kills the variables which
have its roots) and these differences:

- only the types whose *memory value* may refer to a cell have roots (`viewShape`: slices,
  vectors, iterators, arrays as variables, the closures to a slice or a vector, and
  tuples/`ControlFlow`s of those): a structural test on the descriptor, where M.0 walks the
  variants with a fuel. A closure to a slice or a vector may be the setter of a borrow; any
  other one is held by value (the function writing back an array borrowed as a slice, which
  is therefore still readable after a store through the slice);
- within an expression, a value held while its siblings are evaluated must not have a root
  they store into (`held`), and a sibling evaluated after a store sees the variables of the
  store killed;
- the arguments of a call to the crate must have pairwise disjoint roots. The callee has a
  *summary* (`Summary`, the oracle of the check): the arguments it may store into, and those
  its value may refer to; the value of the call has the roots of the latter, and a new one.
  `ownFn` returns the summary of the body it accepts (an argument of array type is in
  neither list: the callee works on a copy);
- a loop *verifies* its guess (the roots of its state, the stores of its body): the body is
  analysed once more on the guess and must stay within it, so the proof never looks at the
  iteration which found the guess;
- the descriptors of the primitives on views and of the borrows are checked to have the shape
  of their signatures (`primShape`, `borrowShape`), from which the proof reads the casts of the
  IR (they reduce by reflexivity at the shape).

Writing the proof found four holes in M.0's check, none of which Rust-derived code reaches
(the borrow checker excludes them) but which the check was supposed to exclude by itself:
(1) `(s, back x)`, a view read *before* a store in the same expression and kept, is accepted
and its first component is the updated slice in the C; (2) two applications of setters of the
same container in one expression; (3) `f(s, s)` when `f` stores into its first argument and
reads the second; (4) when the fuel of the loop fixpoint runs out the last guess is used
unverified. The rule "a callee whose output holds no view stores into nothing" is an
assumption on the callees, which the proved check does not make.

**M.3 The theorem** (`MemCorrect.lean`). `execM_of_execU`: for `s` with
`ownStmt oracle ctx n s = ok r`, environments which agree on the live variables (`Inv`), and
`s.execU env = some v`, there are `m`, `h'` with `s.execM I me h = some (m, h')`,
`ofM h' τ.value m = some v`, `m` rooted at `r.roots`, and a `Step` from `h` to `h'` which
stores into `r.stored` only. The roots get a meaning from an *ownership map* `ρ` from the
cells to the roots (a cell has one root, so values rooted at disjoint roots refer to disjoint
cells; a fresh root of the check need not be new, only the cells are, which is what makes the
loops go through without any freshness invariant). `Step ρ h ρ' h' S`: the heap grows, the
cells keep their roots, the cells whose root is not in `S` are unchanged; `Valid.step` and
`Inv.step` are the frame. The proof: the expressions by mutual structural induction
(`evalM_ok`, with `callPure_ok` for the calls), the statements by induction on the size
(`execM_ok_aux`, as `execU_of_exec`), the loops by `loopU.partial_correctness`, the `switch`
by `elim_rel_cast` on the tagged alternatives, the primitives on views one by one
(`callStmt_ok`, `borrow_ok`, `applyM_store`).

**The calls** are assumed to meet a contract, `CallOK`: on arguments which read back to values
and refer to pairwise disjoint, allocated cells, when the function of the model returns, the
memory implementation returns a value which reads back to it, stores only into the cells of
the arguments its summary names, and its value refers to cells of the arguments its summary
names or to new ones (`crateCall_ok` turns it into a `Step`).

**The functions** (`fnM_ok`): the contract, on the body. For `ownFn oracle s = ok (st, rf)`
and arguments which read back to an environment and refer to pairwise disjoint, allocated
cells: when `s.execU` returns `v`, `fnM I s` returns a memory value which reads back to `v`,
the cells no argument of `st` refers to are unchanged, and the value refers to new cells or
to cells of the arguments of `rf`. The ownership map it starts from gives a cell the index of
the argument which refers to it (`paramOwn`; the disjointness makes it a function), so the
roots of the check of the body are the parameters and `Step`, `Rooted` read as the contract.
What separates this from `CallOK` is the link between the body and the function of the model
(below).

**Tests** (`Tests/Mem.lean`, by `#guard`: `by decide` on the check of a loop takes 20 GB in the
kernel). The hand-written terms through `ownFn`, with the summaries (a store through the
borrow of an element of a vector stores into the vector; an array borrowed as a slice, stored
into and written back stores into no argument; an iterator refers to its slice); a store
through a slice whose old value is read afterwards is refused (`useAfterStore`), the same
with the old value dropped is accepted; a store through a view of a cell, read back through
the cell.

**On curve25519-dalek** (`build/dalek-trial/MemOwnDalek.lean`, `#mem_own`; output
`memown.txt`). The generic bodies of the crate through both checks, the summaries of the
proved one a fixpoint of `ownFn` over the bodies, iterated from the summary which stores into
nothing and refers to nothing (reached; nothing is known of a function whose body is not
compiled or is refused). Of the 1,433 bodies compiled to the IR, `Own.check` accepts 1,428 and
`Mem.ownFn` 1,378, all among the 1,428. The 50 it refuses:

- 32 loops (straus, precomputed straus, pippenger) whose body function is not compiled to the
  IR (`LookupTable::select`, `Ord::min`, ...): nothing is known of the callee, which may then
  store into the vectors the loop passes it at every iteration. M.0 accepts them by its
  assumption on the callees whose output holds no view.
- 18 loops of the batch functions (`internal_invert_batch`, `to_montgomery_batch`,
  `compress_batch_alloc`, `double_and_compress_batch`) whose state holds *two* views (two
  slices; an iterator on a slice and a vector). A value has one set of roots: each view of
  the next state gets the roots of both, and the call of the body on them has aliased
  arguments. The fix is roots by position (a tree along the tuples and the `ControlFlow`s,
  in the check, in `Rooted` and in the summaries); not done.

The measurement changed the check twice. The function writing back an array borrowed as a
slice had the root of the cell of the slice, so was dead after a store through it (the
hand-written `arr_slice_set`, and 6 bodies, `invert_batch`): only the closures to a slice or a
vector have roots now. The value of a call had the roots of all the arguments (20 bodies: the
loops whose state holds one view next to a slice they read, and two of their callers): the
summaries now say which arguments the value may refer to. 1,352, then 1,358, then 1,378.

Counting the bodies accepted *with every function of the crate they call*, transitively (what
a theorem on the crate would cover): 679, for 693 with `Own.check`. The bound there is the
compiler to the IR, not the discipline: 127 functions with a deep term which an accepted body
calls are not compiled, or refused.

**Left.**
- *The crate level.* `CallOK` is still a hypothesis of `execM_of_execU`. `fnM_ok` proves it
  on the body of the callee; closing the loop needs `compile_execU` (the body runs as the
  function of the model), the transport of `ofM` across an instantiation (flat type
  arguments), and the order of the calls: the summaries are a fixpoint of `ownFn` over the
  crate, a function follows from its callees, and recursion needs a fixpoint induction, as
  L.5.
- *M.4, the printer on `execM`.* The proved discipline in place of `Own.check`; the check of
  the supported types; the evaluation order of the expressions (the printer builds expression
  strings evaluated after the statements they emitted: with the `held` rule the order does not
  matter, but the model evaluates in order); `as_mut_slice`, whose backward function the
  model holds by value (`Array.from_slice a`, the original array when the slice has another
  length) where the C copies the current cell.
- *The lifetime of the cells.* The cells of the locals are not freed at the return of a
  function: a view of a local array which escapes is a dangling pointer in the C, which M.0's
  `escape` check excludes and the model does not see.
- *M.5*: views inside values held by value.

### M.4 The printer on the memory semantics (2026-12-14)

The C printer renders `Stmt.execM` and runs the proved discipline: `Own.check` (M.0) is out
of the printer. What it took is the list of the places where the C the printer wrote was not
what `execM` does, each closed on the side where it was cheapest (the model, the printer, or
a check), and a check for what the model does not see.

**The model: `lift` on a view.** `lift` (`toResult`) fell back to the function of the model:
its value was held by value, a snapshot of the slice, where the C returns the pointer. dalek
lifts a slice 53 times (`↑(Array.to_slice a)`). `primM` now gives the memory value itself,
`ownCall` the roots of the argument, and `callStmt_ok` has the case (`primShape_lift`).

**The printer: the order of the operands.** `execM` evaluates the operands of an operation in
order, each having its value before the stores of the next ones; the printer built one C
expression, evaluated after the statements of all its operands, in an order C does not fix.
Two programs the discipline accepts (rightly: `execM` agrees with `execU` on them) and the
printer got wrong: `(f(s), g(s))` when `g` stores into `s` and `f` only reads it, if C runs
`g` first; `(a, back x)` when `back` stores into the cell of the array variable `a`, whose
first component is a copy of `a` *before* the store in the model, and was read after it in
the C. So: a call to the crate inside an expression is a statement of its own, and an operand
is bound to a variable before the statements of the operands after it (`hold`: unless it is a
constant, or a variable which is not an array, since the variables of the C are assigned
once and only the storage of an array variable is stored into).

**The printer: `as_mut_slice`.** The backward function is `Array.from_slice a` on the array
of the borrow, held by value. The C wrote the slice back into the *current* copy without
looking at its length; it now keeps the array of the borrow and copies the slice when it has
the length of the array.

**A check: the types.** The model holds by value a structure, the elements of a container and
the values of the type of a type parameter: a view there is a snapshot, and a pointer in the
C. The printer refuses, where it defines the C types (`needType`, `noViewIn`): a structure
with a field, an array, a slice or a vector with elements, holding a slice, a vector or an
iterator; a type argument and a global holding one. A tuple and a `ControlFlow` hold views as
they are. This replaces `nested` of M.0, and is where M.5 starts.

**A check: the lifetime of the locals** (`MemLife.lean`, `Mem.lifeFn`, not proved). `execM`
frees no cell; a C local dies with its block. M.0 looked at the value of the function
(`escape`) and nothing looked at the blocks: a view of an array declared in a branch or in a
loop body and assigned to a variable outside is a dangling pointer the printer wrote without
a word (and M.0 did not see the temporary an array which is not a variable is viewed
through). `lifeFn` gives every value a level, the depth of the deepest block one of whose
locals it may be a view of, and refuses a value which leaves a block of its level: the
branches, the loop bodies (run on the level of the states they give, which must not deepen),
the function. A total function, by structural recursion, with the summaries of the callees
for the arguments a result may refer to.

**The driver.** `printFunction`: `compile`, `Mem.ownFn` on the generic body (what `fnM_ok` is
about; the instances only differ by flat type arguments), `Mem.lifeFn`, then the printer.
`memOracle` computes the summaries as a fixpoint of `ownFn` over the bodies, each compiled
once (an empty table, nothing known of anyone, when none is reached in 64 rounds). `#deep_c`
reports the refusals of the two checks apart.

**Tests.** `Tests/Mem.lean`: `lifeFn` on the hand-written terms and on two statements (a view
of a local of a branch which leaves it, refused although the function returns a scalar; the
same on a parameter, accepted), `holdsView`. Two deep terms in the differential test of the C
(`Tests/C/harness.c`): `arr_hold` (the array of the pair is the one before the store) and
`arr_from_slice` (a slice of another length gives the array back). The harness had not run
since the tests of the compiler to L joined the crate: `run.sh` now names the crate (the
models of `Tests/Model.lean` are another one) and `harness.c` defines the two functions which
have no deep term. 37 checks, and the 9 of the `loops` crate, pass.

**On curve25519-dalek** (run M4; `c/dalek-M4.c`). 1,313 of the 1,616 instances print, to
23,831 lines which `cc -Wall` compiles without a warning; they were 1,391 under M.0. The 78:

- 50 more refused by the discipline (55, for the 5 of M.0, which it refuses too): the 32
  loops whose body function has no IR, and the 18 loops whose state holds two views (M.1 to
  M.3 above);
- 28 for a type: the functions of `VartimePrecomputedStraus`, a structure holding a vector.

None is refused by `lifeFn`, on the instances or on the 1,378 generic bodies the discipline
accepts. The L program is unchanged (1,396).

**What is trusted now** (the header of `CPrint.lean`): the correspondence between the heap of
`execM` and the memory of the C, of which the lifetime of the locals (checked by `lifeFn`),
the types (checked by `noViewIn`) and the order of evaluation (by construction of the C) are
the parts made explicit here; the rendering of the types and of the primitives, as before.
The in-place stores are no longer in it.

**Left.**
- *The crate level*, as after M.3: `CallOK` across the crate (the induction over the calls,
  `compile_execU`, the instantiation).
- *Roots by position*: the 18 loops.
- *The lifetimes in the model*: cells of locals freed at the end of their block in `execM`,
  and `lifeFn` (or the levels in the discipline) proved sufficient. The printer could then
  lose the copy of `as_mut_slice` (a view of the array variable itself), which needs the
  borrow to be a view of the cell of the variable in the model.
- *M.5*: the views inside the values held by value (the 28 instances).

### The function theorem of the compiler to L, on the IR alone (2026-12-15)

`fn_correct` took a deep term and its IR: one statement for the two compilers. Its proof used
the first in one line (a value of the term is a value of the unchecked semantics of its IR,
by `compile_correct` and `Stmt.execU_of_exec`); the rest was already about the IR, as the
statement theorem is (`stmt_correctO … s.execU`). The two are now apart
(`CompileLCrate.lean`):

- `CalleeOKU name sm run`: the contract of `CalleeOKR` for a partial function `run` to the
  values (`run xs = some v` in place of `Option.ofResult (impl xs) = some v`);
- `fn_correctU`: for a statement `s` compiled by `compileFn` to the function of the program at
  `name`, `CalleeOKU … name (summ name) s.execU`. No deep term, no model of the function (the
  models of its callees remain, in `hcal`: the semantics of a call in the IR is the function
  of the table of the crate). It says more than `fn_correct` did: it holds on the runs where
  the checked semantics fails and the unchecked one returns (an overflow which wraps);
- `CalleeOKU.toV`, and `fn_correctV` (hence `fn_correct`) as their composition with
  `compile_correct`: the statements of the crate theorems are unchanged.

`fn_correctU` depends on the axioms of the others; `Aeneas` and `tests/lean` build. The
README states the two in two sections (`README.DEEP.md`: "Compiler correctness theorem from
the IR to L", then "Both compilers composed: from the deep terms to L"). A crate
theorem on the IR alone would need, for the calls, that the function the table gives a callee
computes what the IR of the callee does, which is `deep_eq` and `compile_correct` again: not
stated.

### The modinv example on arrays of limbs (2026-12-15)

The worked example (`tests/src/modinv.rs`, `tests/lean/Modinv/`) computed on words. It now
computes on arrays, to show how they are handled: the same field (`P = 2^32 - 5`, so the
values of the harnesses are unchanged), a residue as four limbs in radix `2^8`, each in a
`u64` (the layout of Poly1305's or Curve25519's limbs, small). `to_limbs`, `of_limbs`,
`carry_pass` (a pass of carries on its own array, with the carry out), `carry` (the carry out
folded back with `2^32 = 5`, until there is none), `mul_limbs` (the columns of the schoolbook
product, folded, then carried: two nested loops over the limbs), `pow_limbs`; `mul_mod`,
`pow_mod`, `inv_mod` on words from them. 24 definitions with the loops.

**What it took.** Both back ends take all 24 as they are (C 24/24, the harness with its 8
checks unchanged and 6 on the limbs; L 24/24). `#deep_l_theorem` did not: the crate is the
first with *consumed parameters* (the loops own the array they update) *and a pure callee*
(the constant `P`). The call sites of a pure callee need that it consumes nothing
(`CalleeOKV.pure`), which was `rfl` on summaries with `consumed := []` written out, and does
not reduce on the table by name used otherwise. The driver now evaluates it (`l_pure`, by
`native_decide`, only when a definition consumes a parameter) and the tactics take it
(`l_site ih hp`, `l_callees`, `l_crate_callees`: `CompileLAuto.lean`, `LDriver.lean`). The
22 definitions on arrays, summaries and loops included, went through `l_defs_ok` and
`l_crate_callees` unchanged.

**What the example shows** (`Modinv/ExampleL.lean`, since folded into `Modinv/EndToEnd.lean`).
- `inv_mod_l`, on words, as before (through `calleeOKR_plain`: the contract of a function
  which consumes nothing, without the conditions on the summary).
- `mul_limbs_l`, on arrays: `Limbs mem off a` (the four words of the arena at `off`, below
  `TOP`, are the limbs of `a`) is what `Rep` at the layout `block word 4` unfolds to
  (`rep_limbs`), and the L function, on the offsets of two blocks holding the limbs of `a` and
  `b`, returns the offset of a block holding those of the product, with `MemExt`: a new block.
- The runs, by `L.run` inside Lean: `to_limbs` returns the offset of a new block; `carry_pass`
  stores into its block and returns its offset; `mul_limbs` writes a third block; an
  inversion takes 256 words (64 blocks: nothing is freed) and aborts in 255. The summaries
  (`lSumm`): 12 parameters consumed, 5 of 5 stores in place, 13 transfers and no copy at the
  calls.
- `Modinv/L/run.sh` ran the interpreter of con-agua in an arena of 16 words: 4096 now.

`README.DEEP.md` has the two theorems, the snippets of the C on the new source, and a section
on the L of the arrays. `Aeneas` and `tests/lean` build; the C harness (14 checks) and the
interpreter of con-agua (8 samples) agree with Lean.

### The example, end to end in one file (2026-12-15)

`tests/lean/Modinv/EndToEnd.lean`: the modinv crate from the Rust to L in one file, which
imports the generated translation and the library only. `inv_mod` through every step, each
with what it produces and the theorem which relates it to the step before: the model (values
by evaluation); the deep term (restated, `rfl`) and `deep_eq`; the IR (shown as C by the
printer) with `compile_correct` and `compile_execU` instantiated; `#deep_l_theorem modinv` and
the L function (printed one statement per line by a display helper of the file, `showL`),
which is `compileFn` of the IR (`toL`, compared); the runs of `L.run` against the model on
eight words; `l_correct` and `inv_mod_l`. Then the arrays (the L of an allocation and of a
store in place, the summaries, the runs on the arena, `mul_limbs_l`), and the check that
`#deep_l` prints the program of the theorem. The outputs shown are pinned (`#guard_msgs`,
`#guard`): the file fails to build when one changes.

`Modinv/ExampleL.lean` is folded into it (two files could not both run `#deep_l_theorem
modinv` under one root: it defines `lDefs`, `lSumm`, `lProg` in the namespace of the crate);
`Example.lean` keeps the way to the IR and to C. `tests/lean` builds.

2026-12-16: the IR is shown as its term too, not only as the C of the printer: an equation
`compile f.deep = .ok (…)` by reflexivity for `inv_mod` (with how to read the two layers,
statements and expressions), for the loop of `carry_pass` (a closure in the deep term, a
statement in the IR) and, with the arrays, for `to_limbs` (the array literal, a value, next to
the L which allocates its block). 2026-12-17: each of the three terms is followed by the C the
printer writes for it (`showC`, pinned), with what corresponds to what.

### M.5 The structures which hold a view (2026-12-15)

The model held a structure by value: a view in a field was a snapshot there and a pointer in
the C, and the printer refused the type (on dalek, the 28 instances of
`VartimePrecomputedStraus`, a structure holding a vector). A structure or an enumeration now
holds the views of its fields: in the memory values, in the semantics, in the discipline and
in the theorem, and the printer renders these types. This is one part of M.5 of three: the
elements of a container and the values at the type of a type parameter of a function are
still held by value (below).

**The memory value.** `MVal.struct v mk ms`: the variant, the memory values of the fields,
and the constructor of the variant as a function of the values of the fields (`mk : HList Δ
→ β`, at any types: a ghost, which only the read-back looks at; the C holds the tag and the
fields). The model stays flat by default: a structure none of whose fields refers to a cell
is `val x` as before, so the structures of scalars, which are most of them, are untouched
(`MVal.fields?` gives the fields of a `struct` only when one refers to a cell). A field of
array type is held by value (`fieldsByVal`: it is not the cell of a variable, `ref`, which is
an entry of an environment only), as the C `struct` holds the array.

**The read-back.** `ofM` at `.adt T targs cargs` on `struct v mk ms` reads the fields at the
types of the fields of the variant `v` of `T`, at the arguments of the type (`subst targs
cargs`), and gives `mk` of their values (`structOf`) provided the types agree (a classical
test, as `castTo`) and the value *is* the variant `v` with these fields: `Canon`, the notion
of the compiler to L (every elimination of the value applies the alternative of `v` to the
fields), restated in `Mem.lean` on the eliminator of the table (`TypeRef.elim?`). No new law
on the instances: a constructed value is canonical by `CtorFn.elim_ctor`, and the projections
and the eliminations of a canonical value are its fields by `ProjFn.proj_elim` and
`ElimFn.elim_canon`. The fields of a variant are not subterms of the type, so the read-back
is no longer a structural recursion on the type: it is a well-founded recursion on the memory
value, then on the type (`ofMs`, the read-back of a list, joins the mutual block). Its
equations unfold as before, on a memory value headed by a constructor.

**The semantics** (`MemExec.lean`). `ctor`: the arguments of array type are copied
(`fieldVals`); the constructed value by value when no field then refers to a cell, a `struct`
of the memory values of the fields otherwise. `proj` of a `struct`: the memory value of the
field. `switch` on a `struct`: the branch of its variant,
its fields bound to their memory values (`bindParams`, the binding of the parameters of a
function: a field of array type is copied into a local of the branch); on a value of the
model, the eliminator as before.

**The discipline** (`MemOwn.lean`). `viewShape` descends into the ADTs: the fields of the
variants at the arguments of the type, those of array type apart, with fuel (64) against the
recursive types, beyond which a type is taken to hold a view. A structure has the roots of
the fields which may hold one (`fieldRoots`); a projection and the fields a `switch` binds
have the roots of the structure when their type may hold a view, and none otherwise. The IR only knows that the *denotations* of the descriptors it carries agree with
the type (`hf`, `hp`, `hs`); the read-back is at the descriptors of the variants. So where
the structure has roots, the fields of the constructor, the type of the projection and the
shape of the `switch` are checked to be those of the variants at the arguments of the type
(`ctorShape`, `projShape`, `switchShape`; the compiler to L checks the shape of a `switch`
the same way, `checkShape`).
A structure without roots refers to no cell, is a value of the model, and nothing is checked.

**The proof** (`MemCorrect.lean`). `locs_of_flat` by induction on the fuel (`locs_of_flatS`
for the fields: an array held by value refers to no cell). `evalM_ok`: the constructor by
`fieldVals_ok`, `ofM_struct_ctor` (the constructed value is canonical) and
`fieldRoots_rooted`, the projection by `ofM_struct_proj`. `execM_ok_aux` has a third part, the branch of a variant
on the fields of a structure held with them (`bindFields_ok`), next to the part on the
alternatives of the eliminator, which is now for any roots of the fields (the fields of a
value of the model refer to no cell). The `switch`: on a `struct`, `Canon.elim` turns the
eliminator of the unchecked semantics into the alternative of the variant, which `getV_cast`
carries across the cast of the shape (the lemmas of `CompileLStmt.lean` on the alternatives,
restated upstream). The statements of `execM_of_execU` and `fnM_ok` have not changed. No
`sorry`; `propext`, `Classical.choice`, `Quot.sound`.

**The lifetimes** (`MemLife.lean`, not proved). A structure had the deepest level of its
fields already; the fields a `switch` binds now have the level of the scrutinee (they were
values of the model, at level 0), and a projection the level of the structure when its type
may hold a view.

**The printer.** `needType` no longer refuses a structure with a field holding a view: the C
`struct` holds the pointer where `struct` holds the view, a copy of one copies the pointer,
and a field of array type is copied by the assignment as it is by `bindParams`. Nothing else
changes in the C. The elements of the containers, the type arguments of the functions and the
globals are checked as before (`noViewIn`; an array of structures holding a slice is
refused).

**The arrays in the structures.** The first version let `viewShape` say of a structure what it
says of a tuple: that it may refer to a cell when a component is an array (a memory value of
array type may be `ref`, the cell of a variable). On dalek that gave a root to every point and
field element, parameters included: 1,146 instances printed for 1,313 (107 more
`useAfterStore`, 88 more `aliasedArgs`: `a.mul(a)`). The values of the expressions are never
`ref` (a variable of array type is read by copy), but the proof does not carry that, and
does not need to: the constructor copies its arguments of array type, the read-back of a
`struct` asks for it, and an array field then counts for nothing in `viewShape` and in
`fieldRoots`. A structure of arrays and scalars has no root, as before M.5; a tuple is as it
was.

**Tests.** `Tests/Mem.lean`: a structure and an option holding a slice, built, projected,
matched and stored through (`pair_view_set`, `opt_view_set`: they store into the argument and
their value refers to it); the structure read after a store into the cell of its field,
refused (`pair_view_keep`), and its scalar field too (`pair_view_scalar`: a structure has one
set of roots); a structure holding a view of a local, refused by `lifeFn` (`pair_local`);
`viewShape` on structures of slices, of arrays, of both; the types the printer renders (a
structure of a slice, not an array of them). `pair_view_set` and `opt_view_set` are in the
differential test of the C (the store through the field is into the buffer of the caller):
40 checks, and the 9 of `loops`, pass. `Aeneas` and `tests/lean` build.

**On curve25519-dalek** (run M5b; `c/dalek-M5.c`). 1,341 of the 1,616 instances print (1,313
before), to 23,979 lines which `cc -Wall` compiles without a warning: the 28 instances of
`VartimePrecomputedStraus` (a structure holding a vector of arrays of points, and the
enumeration of the back ends around it, which a `switch` takes apart), and no other change:
the discipline refuses the same 55 instances, accepts the same 1,378 of the 1,433 generic
bodies (`memown.txt` is unchanged), and `lifeFn` refuses none. The L program is the same file.

**Left.**
- *M.5b, containers of containers*: a slice of slices, a vector of structures holding a
  vector. The cells hold values of the model; a cell of memory values needs the read-back to
  recurse through the heap (by fuel, or on a shape), and the frame conditions per cell.
- *M.5c, the type parameters of the functions*: a value at the type of a type parameter is
  held by value, so an instance at a type holding a view is refused; `fnM_ok` is on the
  generic body, whose instances differ by flat type arguments only.
- *Roots by field*: a structure has one set of roots, so a store through one field kills the
  structure (`{ self with v := v.push(x) }` reads `self` after the store and is refused),
  as a loop state holding two views is.
- As after M.4: the crate level (`CallOK` across the crate), the lifetimes in the model.

### M.5b The containers of containers (2026-12-17)

The buffer of a vector or of a slice held values of the model: an element which holds a view
(a vector of vectors, a slice of slices, a vector of structures holding a slice) was a
snapshot there, and a pointer in the C, and the printer refused these types. The buffer of
such a container is now a cell *of memory values*, in the model, the semantics, the
discipline and the theorem, and the printer renders vectors and slices of such elements.
Arrays of such elements, the iterators on such slices, and the views at the type of a type
parameter of a function are still refused. On dalek nothing changes: no instance was refused
for such a type.

**The heap.** A location holds a `Slot`: a cell of elements held by value, as before
(`flat`), or a list of memory values (`nest`). `Heap.cell` and the operations on the cells of
values are unchanged (the whole layer on them, `seg`, `store`, `readSlice`, is untouched);
`Heap.nest`, `allocN`, `putN`, `storeN` are their counterparts. The frames are stated on what
a location holds (`Heap.slot`): `Step.frame`, `ofM_congr`, the contract of the calls.

**The views of such a cell: `MVal.deep c inner`.** The view `c` (a slice, a vector), with the
list `inner` of the cells its elements refer to. The list is a ghost, and it is what keeps the
rest of the development as it was. The cells a memory value refers to (`MVal.locs`) were the
cells it reaches, because a cell held values of the model; with memory values in the cells
this would be a reachability through the heap, and every invariant on `locs` (`Rooted`, the
frame of the read-back, the contract of the calls, the roots of the arguments) would have to
be restated on it. Instead `locs (deep c inner) = c.locs ++ inner`, and the read-back *checks*
the list: `Heap.segN` gives the elements of a segment only if the cell is not in `inner` and
the cells the elements refer to all are. A memory value which reads back then refers
(syntactically) to every cell it reaches: `Rooted`, `Inv`, `Valid.step`, `CallOK`, `fnM_ok`
keep their statements, and hold hereditarily. The semantics maintains the list: a store of
`m` in the buffer appends `m.locs`. A stale list (an alias from before a store) makes the
alias unreadable, which the discipline does not need: it is dead.

**The read-back and its termination.** `ofM` at a slice or a vector type, on a `deep` view:
the elements of the segment, read at the element type by `ofML`. The recursion was on the
memory value, then on the type (M.5); the elements of a cell are not parts of the view. The
measure gets a first component, the number of cells the memory value refers to: a `deep`
view refers to one more cell than `inner` has, and `ofML` reads an element only if it refers
to `inner.length` cells at most (a bound it carries: no hypothesis on the heap is needed in
the termination proof). Parts of a memory value refer to fewer cells or as many, and are
smaller. The termination goals are arithmetic (`mval_decreasing`).

**The semantics.** A buffer is a cell of memory values when its elements may hold a view,
which is a property of the element type: `deepTy` (`holdsF`, with fuel through the ADTs: the
predicate of the printer, `holdsView`). `Vec::new` allocates one at such a type. On a `deep`
view at such a type: `push` stores the memory value of the element (the buffer moves when it
is full, as before); an element read (`[i]` on a vector or a slice) *is* its memory value, a
view of what the container refers to; a store of an element (`sliceUpdate`, the setter of a
borrow) stores the memory value; the borrow of an element is its memory value and its setter.
`len` is the function of the model on the read-back, as before.

**The discipline.** An element read from a container of memory values has the roots of the
container. An element stored into one is *moved* into it: its roots must be disjoint from
the roots of the container (`aliasedArgs`: the same row pushed twice, a row of a vector
stored into the vector), and the container then has the roots of both. The disjointness is
what the proof needs to read the element back after the store (the cell stored into is not
one the element refers to, which would be a cycle). The operations the semantics does not
render on memory values are refused on a container whose element type is `deepTy`
(`Violation.nested`): the slice iterators, the primitives and the borrows on arrays. The
shapes of `[i]` are checked when the elements hold views (the type of the element read is the
descriptor the elements are read back at).

**What the discipline still refuses: a store into an element.** `vv[i].push(x)` borrows the
row, stores into it, and writes it back. The row and its setter have the roots of the vector,
so the store into the row kills the setter (`useAfterStore`). Accepting it needs the borrow
to split the roots (the row apart from the rest of the vector) and the elements of a cell to
refer to disjoint cells, an invariant on the heap which nothing states yet: it is the same
extension as the roots by field of a structure and by position of a loop state. A row read
from a vector can be stored into (the vector is then dead), and a row can be replaced.

**The proof** (`MemCorrect.lean`, 4,348 lines). The existing proofs were kept: the frames are
restated on slots, a refusal is inverted by `OM.else_ok`, and the cases of the primitives are
one more bullet each, after those of the cells of values (a primitive which the semantics
does not render on a `deep` view falls back to the function of the model, the generic case).
New: the lemmas on `ofML` (an element, a longer bound, an element appended or replaced), on
the segments (`Heap.segN_locs`, `Heap.storeN_ok`), `ofML_push` and `ofML_store` (the elements
read back after a store, in a heap which holds the same at the cells they refer to), and the
cases: `Vec::new` at an element type which holds views, `[i]` on a slice and on a vector,
`push`, `sliceUpdate`, the borrows of an element of a slice and of a vector, the application
of their setters (`applyM_store`, which now takes the roots of the element). The statement
of `execM_of_execU` has not changed (the frame of a `Step` is on slots); the frame of
`fnM_ok`, and of the contract of the calls, is on slots. No `sorry`; `propext`,
`Classical.choice`, `Quot.sound`.

**The lifetimes** (`MemLife.lean`, not proved). A container has the deepest level of the
elements stored into it (`push`, `sliceUpdate`, the setter of a borrow at an element type
which holds views), and an element read from it has its level.

**The printer.** `needType` no longer refuses a vector or a slice whose elements hold views;
the C is what it was (an element is read and stored as a C value: the `struct` of a view is a
pointer and a length). It still refuses an array or a slice iterator with such elements, a
type argument of a function and a global.

**Tests.** `Tests/Mem.lean`: a vector of vectors built (`vv_new`, `vv_push`), read
(`vv_get`), a row stored through (`vv_row_set`) and replaced (`vv_set`); a slice of slices
read and stored into (`ss_get`, `ss_set`): the summaries (`push` stores into the vector,
which then refers to the row too). Refused: the same row twice (`vv_push_twice`), a row
stored into its own vector (`vv_set_own`), the vector read after a store into a row
(`vv_row_keep`), a row borrowed, stored into and written back (`vv_row_push`), an iterator
(`ss_iter`); a vector holding a view of a local is refused by `lifeFn` (`vs_local`). Seven of
these are in the differential test of the C, which checks the pointers (the row is in the
vector by its pointer, the store through a row is into its buffer): 47 checks, and the 9 of
`loops`, pass. `Aeneas` and `tests/lean` build.

**On curve25519-dalek** (run M5d): 1,341 of the 1,616 instances, the same C file as M.5
(`c/dalek-M5.c`), the same 55 refusals of the discipline; the L program is unchanged.

**Left.**
- *Arrays whose elements hold views* (`[&[u8]; 2]`, the usual way to build a slice of
  slices): an array held with its elements as a value, a variable of such a type as a cell of
  memory values, the literals, `arrayToSlice`.
- *The iterators* on a slice whose elements hold views (`next` builds an `Option` of a view).
- *A store into an element* (above), with the roots by field and by position.
- *M.5c*, the type parameters of the functions; the crate level and the lifetimes in the
  model, as after M.4.

### M.5c The type parameters which hold views (2026-12-17)

The body of a generic function is one statement, over descriptors with type variables, and
the C is printed once per instance. The memory model read a value at the type of a type
parameter by value only, and the discipline gave it no root: sound for the instances at
types which hold no view, which is what the printer required (`a type argument holding a
view` was refused). The memory semantics, the read-back and the discipline are now those of
the body *at an instance*, and the printer checks and prints the instances at types which
hold views. On dalek nothing changes: no instance was refused for its type arguments.

**The instance: `TVars`.** Which type parameters are instantiated with a type which holds
views (`holds`), and the closed descriptors they are instantiated with (`desc`). It is a
class, for one reason: nearly every definition and lemma of phase M depends on it (through
the read-back), and an instance argument threads it through the 7,000 lines without touching
their text; the sections declare `[TVars N]`. There is no global instance (`TVars.flat`, no
parameter holds a view, is a definition which the tests make a local instance): a definition
which forgot the variable would silently be about the flat instances, and it does not
elaborate instead. `execM_of_execU` and `fnM_ok` hold for any instance.

**The read-back.** At `.var i`: a value held by value as before; any other memory value, when
`holds i`, at the descriptor `desc i`, cast to the type of the parameter (`ofM_var`). The
descriptor is closed (`Ty.vars = 0`, checked by the clause): the measure of the read-back
gets a component before the size of the type, the number of type variables of the type, which
is what decreases there (the memory value is the same, and the descriptor is no smaller).
When `holds i` is false only values of the model read back, so a type parameter which holds
no view is a flat type (`locs_of_flat`), whatever the descriptor.

**The types.** `holdsF` and `viewShapeF` at `.var i` are `holds i`: a value at the type of
the parameter has roots, a variable of that type keeps them, and a vector or a slice of such
values is a buffer of memory values (M.5b), so that `Vec<T>` in a generic body is, at each
instance, the buffer the C has.

**The semantics** has no new clause: a generic body can only move a value of the type of a
parameter (into a variable, a tuple, a structure, a buffer, a call), and `execM` moves memory
values as they are. What it does with one by value (an array literal, a primitive on arrays)
is refused at such an instance, by the type check of the printer or as `nested` (M.5b).

**The summaries are those of an instance.** `pair_swap<T>(p: Pair<T, T>) -> Pair<T, T>`
returns a value of the model when `T` holds no view, and a value which refers to its
argument when it does. The oracle is `F → List Bool → Summary`: at a call, the discipline
asks for the callee at the type parameters which hold views there (`targs.map deepTy`, the
type variables of the caller resolved by its own instance), and `CallOK` is the contract for
that summary. `ownFn` returns the summary of the body at the instance it is checked at.

**The proof** is the same proof: the instance is a variable of the sections, 28 lemmas which
do not depend on it say so (`omit`), one case is new in the frame of the read-back and one
in `locs_of_flat` (a type parameter which holds no view). No `sorry`; `propext`,
`Classical.choice`, `Quot.sound`.

**The printer.** `printFunction` checks the body at the instance it prints (`tvarsOf`: the
bits are `deepTy` of the closed type arguments), and the refusal of the type arguments is
gone. `memOracle` computes a summary for each function at each instance: the instances with
no type parameter holding a view, as before, and those which the bodies call, transitively
(found from the call sites, `Stmt.calls`); the table is keyed by the name and the bits.

**Tests.** `Tests/Mem.lean`: `viewShape` and `deepTy` of a type variable at two instances; the
summaries of `pair_swap`, `mk_some` and of a generic `push` (`gen_push`) at the instance
where `T` holds no view and at the one where it does (the vector then refers to the element
pushed); `swap_set`, a closed function which calls `pair_swap` at a type of slices and stores
through the first slice of the result; the table `memOracle` computes for the two: one entry
for each instance of `pair_swap`, the one at slices found from the call. `swap_set` is in the
differential test of the C, which prints `pair_swap__slice_u32` (refused before) next to
`pair_swap__u32`: the store is into the buffer of the second argument. 48 checks, and the 9
of `loops`, pass. `Aeneas` and `tests/lean` build.

**On curve25519-dalek** (run M5e): 1,341 of the 1,616 instances, the same C file as M.5
(`c/dalek-M5.c`); the discipline accepts the same 1,378 generic bodies at the instances with
no view-holding parameter, and the summaries are a fixpoint. The L program is unchanged.

**Left.**
- *The crate level*, as before, of which one part is now explicit: the body of a callee is
  checked at an instance (`TVars`), and the caller reads the arguments at its own descriptors;
  the two read-backs agree by the clause at a type parameter (`ofM_var`), and the induction
  over the calls has to say so.
- *Arrays whose elements hold views*, *the iterators* on a slice of such elements, *a store
  into an element* of a container of containers, with the roots by field and by position
  (M.5b); the lifetimes in the model (M.4).

### Dalek coverage: the plan (2026-12-17, proposed)

**Where the trial stands** (run M5e; the four configurations of the repository in one
program):

| | |
|---|---|
| deep terms which compile to the IR | 1,451 of 1,946 (75%) |
| instances printed to C | 1,341 of 1,616 (83%) |
| instances compiled to L | 1,396 of 1,616 (86%) |
| driver entries skipped (generic functions which nothing instantiates) | 277 |
| deep terms which are not evaluable (15 of them call `get_target`) | 27 |

**These counts are not the measure.** A printed function is usable when every function it
calls, transitively, is printed: the C then links, and the theorem of the crate needs no
assumption on a missing callee. Read off the C file (`build/dalek-trial/closure.py`: the
definitions, the refusal comments, the calls by name), **617 of the 1,633 instances are
closed (37%)**: the 1,616, and 17 functions which the C calls with neither a body nor a
refusal. For one configuration, which is what a machine runs (64bit-tables, selected by
name): 227 of 643 (35%). Closed: the field arithmetic of the 64-bit backend (`mul`,
`square`, `pow2k`, `invert`, `pow22501`, `from_bytes`, `to_bytes`) and, around the points
and the scalars, the copies, the selections, the comparisons and the constants. Open: every
addition, doubling and multiplication of points, the arithmetic of `Scalar52`, and every
public entry point which computes.

A few leaves in a few functions do it. The causes, grouped by the stages below, with the
printed functions each keeps open, those for which it is the only cause, and the closed
instances once the stages up to it are done (upper bounds: a refused function shows its
first blocker only, and its own calls are unknown):

| stage | missing | kept open | sole cause | closed after, of 1,633 | 64bit-tables, of 643 |
|---|---|---|---|---|---|
| today | | | | 617 (37%) | 227 (35%) |
| 1 the target | 9 | 30 | 30 | 656 | 266 |
| 2 `from_fn` | 2 | 234 | 168 | 826 | 366 |
| 3 scalars, ranges | 45 | 224 | 72 | 943 | 391 |
| 4 instances | 72 | 246 | 186 | 1,203 | 480 |
| 5 schemas | 30 | 27 | 19 | 1,256 | 504 |
| 6 back functions | 12 | 90 | 22 | 1,358 | 542 |
| 7 arrays, vectors | 37 | 75 | 13 | 1,412 | 562 |
| 8 residue | 79 | 38 | 11 | 1,509 | 595 |
| 9 `IterMut` | 6 | 118 | 8 | 1,633 | 643 |

The functions with the most dependents: `&FieldElement51 - &FieldElement51` (217: it builds
its result with `core::array::from_fn`), the loop of `FieldElement2625::pow2k` (78: a range
of `u32`), `square2` of each backend (59 each: a loop on the limbs by `&mut`, an `IterMut`),
`Scalar::as_radix_2w` (42: an array borrowed through a range), `conditional_add_l` of each
scalar backend (38 each: the back function of the `IndexMut` of `Scalar52`), `Scalar52::sub`
(35: `wrapping_sub`), `variable_base::mul` (30: `LookupTable<T>::select`, generic with
trait clauses).

The 495 terms which do not compile are two populations. 205 are the instances at closed
types above. 290 are functions with trait clauses which nothing in the crate instantiates,
the public API which is generic in its iterators (the multiscalar multiplications of Straus
and Pippenger and the precomputed ones, `Sum`, the batch operations): 134 call a method of
their own clauses (`into_iter`, `next`, `borrow`), 121 call another such function or its
loop, 32 a function of the standard library, 3 other.

**The constraint.** The trial regenerates the `Types.lean` and `Funs.lean` which the
repository commits, byte for byte: they are what its proofs are about. Nothing below changes
them: no patch of the Rust source, no monomorphisation by Charon (`--monomorphize` gives
another `Funs.lean`, of the instances). Coverage comes from the deep side.
The means, by preference:
1. *an unfolding* (`deep_unfold%`): the call is the code of the definition at the instance;
   nothing to trust, nothing to prove;
2. *a model*: a deep term over what is already compiled, proved equal to the definition of
   the Aeneas library when there is one (`core.array.from_fn` is a definition: no
   assumption), assumed to be the function when it is an axiom (as for `subtle`);
3. *a primitive*: it costs a case in four places (`Prim.def`; the printer and, on views,
   `primM` with its case of the simulation; `CompileLPrim` with its lemma), so the
   primitives which exist per type (`rangeNextUsize`, `cmpI8`) become indexed by the type
   before others are added;
4. *a replacement*: for one function whose generated term uses what the IR has not, a
   hand-written deep term and the proof that it denotes the same function.

**Stage 0, the measure.** No verified code.
- `#deep_report`: every unsupported node of a term, not the first (a collector on `Expr`
  beside `compile`), and the terms unlocked by a set of causes: the upper bounds above
  become counts.
- The drivers take a configuration and a list of roots, and report the instances reachable
  from the roots, printed, closed, and the cut (the missing functions by dependents); the
  calls of a refused function are read off its deep term, and the terms which are not
  evaluable are named. `closure.py` is the stand-in.
- The roots (to choose): X25519 (`MontgomeryPoint::mul_clamped`); the scalars
  (`from_bytes_mod_order_wide`, `from_canonical_bytes`, `+`, `*`, `invert`); the points
  (`decompress`, `compress`, `EdwardsPoint * Scalar`, `mul_base`); the verification of
  Ed25519 (`vartime_double_scalar_mul_basepoint`); Ristretto.

**Stage 1, the target.** A function whose signature is the same in the four configurations
is a dispatcher,
`let tgt ← get_target; if tgt = "64bit-tables" then f.«64bit-tables» … else …`,
with `get_target := ok target`, `target` opaque. Its term has the leaf `@getTarget` and is
not evaluable (15 terms; 9 are called by printed functions, among them `&Scalar + &Scalar`,
`&Scalar * &Scalar`, `Scalar::reduce`, `&MontgomeryPoint * &Scalar`, `mul_base`). The
dispatch becomes a described node, the compilers take the configuration and keep the branch
(`target = t` is a hypothesis of the theorem of the crate, as the models of `subtle` are),
and the output is one configuration: the measure is then per target. Small.

**Stage 2, `core::array::from_fn`.** Two functions (`sub` and `negate` of `FieldElement51`)
call it at a closure: a tuple of the captured values with an instance of `FnMut` whose
`call_mut` is a function of the closed world. The printer gives the instance a name
(`FunName.core_array_from_fn__…`, as it does for a function without a body; today the
definition unfolds to `Vector.ofFnM`, which is not code, and the call is a leaf), and the
trial gives the two instances a body by hand, next to the models of `subtle`: the loop
`a[i] := call_mut (st, i)`, proved equal to the definition. Small, and the largest step:
168 functions have no other cause. **First milestone: X25519 closed** (stages 1 and 2 and
the model of `zeroize` on `bool`: `MontgomeryPoint::mul_clamped`, the ladder,
`differential_add_and_double` have no other missing callee), in C and in L.

**Stage 3, scalars and ranges.** Primitives indexed by the integer type: the ranges and
their `rev` at every type (`Range<u32>`: `pow2k`, `mul_by_pow_2`), `RangeInclusive`;
`wrapping_add`, `wrapping_sub`, `wrapping_mul`; `cmp` (with `Ordering` as a type of the
closed world, like `Option`); `to_le_bytes` at every width; `min` and `div_ceil` as models;
`PartialEq::ne` as an unfolding (`deep_unfold%` on a pure negation). 45 instances. Medium,
mechanical. **Second milestone, with stage 6: the arithmetic of scalars closed.**

**Stage 4, the instances of the functions with trait clauses.** `LookupTable<T>::select`
and its five siblings, and their `Default`: 72 instances call them, at
`ProjectiveNielsPoint` and `AffineNielsPoint`, and 186 functions have no other cause (the
multiplications of a point by a scalar). A function with trait clauses is not in the closed
world, a call to it is a leaf, and `deep_unfold%` does not unfold a body with a loop. The
printer already names the instances of the functions *without* a body (`fun_instances`); it
does so for those with one: from the call sites at closed types and closed implementations,
transitively, a constructor `FunName.f__TYPES__IMPLS` and a deep term, the body printed
under the substitution of the type, const and trait arguments (`PureUtils.subst_visitor`
goes through the expressions), its loops likewise, with `deep_eq` by `deep_rfl` against the
shallow function applied to the instances. A call through a clause is then a call at an
instance, which the printer handles today. The AST, the IR, the compilers and their proofs
do not change: an instance is a monomorphic function of the closed world, and the shallow
model is the generic one. The spike first: `LookupTable<ProjectiveNielsPoint>::select`
written by hand as a model, to see what its body meets in the IR, the discipline and L
before the printer is written. Large (the printer; no proof).

**Stage 5, schemas.** The generic functions of the standard library at an instance, once
the printer names them (stages 2 and 4): a schema is a Lean function from the closed
functions of the methods of the instance to a deep term, with the theorem that it denotes
the library definition; the printer applies it at each instance. `from_fn` (the two models
of stage 2 become instances of it), `Clone`, `Default` and `Zeroize` for `[T; N]`,
`Option::filter` at a closure, a constructor as a closure (`call_once`). 30 instances.
Medium.

**Stage 6, the back functions of the crate.** The `index_mut` of `Scalar52` and `Scalar29`
returns the element and the function which puts it back; its callers bind a variable of
arrow type (`closureVar`: `add`, `conditional_add_l`, `from_bytes`, `from_bytes_wide`,
`shr1_assign`). The call is unfolded where it is made (`deep_unfold%` for a function of the
closed world whose result holds an arrow): the caller then borrows the element of the array
field, which the IR compiles (the setters of borrows). 12 instances, 90 functions kept
open. Small to medium.

**Stage 7, arrays and vectors.** An array or a slice indexed by a range (the sub-slice: a
view with an offset in the memory model, a pointer and a length in L); `Vec::deref` and
`deref_mut`, `is_empty`, `from_elem`; `TryFrom<&[T]> for [T; N]` with the `Result` of Rust
as a type of the closed world. 37 instances. Medium (the sub-slice is a primitive on views).

**Stage 8, the residue**, measured again first, since most of it should have gone: of the
55 refusals of the ownership discipline, 32 are loops whose body has no IR; 18 are loop
states with two views of one buffer (the roots by position, left by M.5b), 5 other. The
constant tables (11: `AFFINE_ODD_MULTIPLES_OF_BASEPOINT`, `ED25519_BASEPOINT_TABLE`, …:
closed data printed as one leaf, to describe as literals and print as `static const`), `?`
on `Option`, the arguments of a panic message (`fmt`), the 15 refusals which are L's own
(9 types, 6 parameters of arrow type).

**Stage 9, `IterMut`.** `for limb in &mut a { *limb *= 2 }` in `square2` of each backend:
the state of the loop holds the composition of the back functions. Two functions, on the
path of every doubling (118 functions kept open, 8 with no other cause). A replacement term
for each (the indexed loop, proved equal with the specification of `IterMut`) rather than
loop states with back functions in the IR; to reconsider if the idiom shows elsewhere.
**Third milestone: the multiplications of points and the verification closed** (stages 4,
7, 8, 9).

**Stage 10, the generic API.** The 290 terms. The instances to print are given to the
printer (the function, its type arguments, the implementations: slices of scalars and of
points), since a wrapper in Rust would change `Funs.lean`; then stage 4 does the work, with
the iterators of the standard library at closed types (`zip`, `Borrow`, the vectors of
tables, which M.5b prints). Large; or these functions are declared outside the measure,
which is the instances the crate reaches.

**Order and checks.** 0, 1, 2 (X25519), then the spike of 4 while 3 is done, 6, 4, 5, 7,
8, 9, 10. After each stage: the tests of the construct (`Tests/`, `tests/src/deep-*.rs`,
one check in the differential test of the C), `pipeline.sh`, the closure per target and per
root in `build/dalek-trial/README.md`, no `sorry`, the axioms. Stages 3 and 7 add
primitives, hence cases in both back ends with their proofs; stage 1 a pass before the
compilers; stage 8 touches the discipline of phase M; the others are on the deep side (the
printer, the elaborators, models and their proofs of equality).

**Risks.** The upper bounds: a function freed of its first blocker meets the next (stage 0
measures it). Stage 4 brings into the C bodies which no stage has seen (the tables of
points in loops, `conditional_assign` on structures): the spike. The lifetimes and the
discipline refuse more as more compiles (the 18 two-view loops are of that kind). The
instances multiply the output (one `select` per table type and configuration): per target,
after stage 1.

**To decide.** The reference configuration and the roots (stage 0). Whether the generic API
is in the measure (stage 10). Whether a replacement term (stage 9) is acceptable where a
general mechanism would cost a phase.

### Dalek coverage, stage 0: the measure (2026-12-17)

The measure of the plan above is now computed by the drivers, and the upper bounds of its
table are counts. No verified code is touched: the compiler, the two back ends and their
proofs are as they were, and the outputs on dalek are the same files, byte for byte.

**Every blocker of a term** (`Blockers.lean`). `Compile.compile` stops at the first node it
does not compile. `Compile.blockers` follows it node by node, in its order, and goes on
where it throws: one function over the deep terms with the position (a statement or a pure
expression) as an argument, since the compiler treats `if`, calls and globals differently
in the two. It follows the discipline of the closures as well (`Stmt.borrowsOk`, with the
same marks), which the compiler only runs on a body it compiled: `closureVar` is listed
next to the leaves (on dalek it is the first cause of 11 terms and occurs in 50). It is no
part of the compiler and is not proved; its specification (a term compiles exactly when it
has no blocker; the cause the compiler reports is the first one which is not `closureVar`)
is checked by `#deep_report check` on every term of the environment: the two agree on the
2,061 terms of the trial. `Compile.refs` lists the functions and the globals of the crate a
term refers to, with their arguments: the edges of the call graph, for a body which does
not compile too.

**`#deep_report`** lists, for each term, every cause; for each cause, the terms where the
compiler meets it first, where it occurs, where it is the only one; and the *unlock sets*
(the sets of causes, with the terms which have exactly those). `closure := "file"` writes
the terms as a graph without edges, which `#deep_closure` counts by group like an output.

**The graph of an output.** `#deep_c` and `#deep_l` take `closure := "file"` and write a
line for each instance they reach: whether it is in the file, the refusal, every cause (the
blockers of a body which does not compile; the message of the back end otherwise), and the
instances its deep term refers to. The worklists of the back ends only follow the bodies
they print; for the measure the instances which only refused functions reach are checked
too, and not printed (dalek has none: every instance is reached from a closed function).
The references of a printed body are checked against the instances the printer records
(they agree on every body). The terms which are not evaluable have their blockers and
references read by reduction, and are named in the log; a callee with no deep term is a
node `no body: name`.

**`#deep_closure "file"`** (`Closure.lean`) measures a graph, without compiling anything:
the instances reachable from `roots`, in the output, closed; for each root, what it reaches
and what keeps it open; by cause, or by `groups` (the stages: a label and the texts a cause
of the stage contains, a group without texts taking the residue), the missing instances,
the instances of the output kept open, those which the group alone keeps open, and the
instances closed once the groups up to it are done; then the cut. `skip` leaves out the
instances of the other configurations, by name: the configuration is a parameter of the
compilers with stage 1. Tests: `Tests/Closure.lean` (a term with three blockers of which
the compiler reports the first; a graph by hand, its measure by roots and by groups, its
file read back).

**The trial.** `GenDalek.lean` and `GenDalekL.lean` write the graphs next to the outputs,
`DeepReportDalek.lean` the one of the terms; `ClosureDalek.lean` holds the stages of the
plan (the texts of their causes), the names which select `64bit-tables` and 19 entry points
of that configuration (X25519, the scalars, the points of the Edwards curve, the
verification of Ed25519, Ristretto), and measures each output three times, and the terms;
`pipeline.sh` runs it last (`closure-TAG.log`), in seconds: to cut the measure another way
is to edit that file and run it again, with nothing to compile. `closure.py`, the stand-in,
is gone. The report runs with `check` (three minutes; the pipeline takes twelve).

**The figures** (run S0), closed instances of those reachable:

| | C | L |
|---|---|---|
| the four configurations | 617 of 1,640 (37%) | 630 of 1,640 (38%) |
| `64bit-tables` | 227 of 649 (34%) | 231 of 649 (35%) |
| `64bit-tables`, from the 19 entry points | 102 of 222 (45%) | 102 of 222 (45%) |

1,640: the 1,616 instances, the 17 terms without parameters which are not evaluable (13
dispatchers, three constant tables, a loop body), and 7 functions without a body
(`Option::filter` at a closure, `zeroize` on `bool` and on an `IterMut`).

By stage, the C of `64bit-tables` (of 649), with the upper bound the plan gave (of 643):

| stage | missing | kept open | alone | closed after | the plan said |
|---|---|---|---|---|---|
| today | | | | 227 | 227 |
| 1 the target | 14 | 58 | 1 | 229 | 266 |
| 2 `from_fn` | 2 | 222 | 98 | 329 | 366 |
| 3 scalars, ranges | 23 | 109 | 1 | 335 | 391 |
| 4 instances | 30 | 90 | 0 | 365 | 480 |
| 5 schemas | 20 | 18 | 6 | 401 | 504 |
| 6 back functions | 23 | 151 | 7 | 468 | 542 |
| 7 arrays, vectors | 27 | 33 | 3 | 490 | 562 |
| 8 residue | 27 | 36 | 4 | 525 | 595 |
| 9 `IterMut` | 4 | 99 | 0 | 649 | 643 |

(*missing*: the instances with a cause of the stage; *kept open*: the instances of the
output which reach one; *alone*: those which nothing else keeps open.) For the four
configurations: 617, 619, 789, 864, 932, 998, 1,131, 1,174, 1,265, 1,640. The L program
follows the C within a few instances at every stage (231, 233, 334, 341, 375, 408, 476,
501, 525, 649): what separates the two back ends is in the residue.

From the entry points (what each reaches, what is missing there, the stages it needs):

| entry point | reaches | missing | needs |
|---|---|---|---|
| `EdwardsPoint::compress` | 21 | 0 | closed |
| `EdwardsPoint + EdwardsPoint` | 16 | 1 | 2 |
| `CompressedEdwardsY::decompress` | 41 | 2 | 2 |
| `RistrettoPoint::compress` | 36 | 2 | 2 |
| `CompressedRistretto::decompress`, `from_uniform_bytes` | 44, 51 | 3 | 2, 7 |
| `MontgomeryPoint::mul_clamped` (X25519) | 43 | 3 | 1, 2, 5 |
| the scalars (`from_bytes_mod_order`, `_wide`, `from_canonical_bytes`, `+`, `-`, `*`, `invert`) | 22 to 41 | 5 to 7 | 1, 3, 6 |
| `EdwardsPoint * Scalar`, `RistrettoPoint * Scalar` | 44, 46 | 6 | 2, 4, 6, 9 |
| `mul_base`, `mul_base_clamped`, `vartime_double_scalar_mul_basepoint` | 51 to 64 | 11 to 13 | all but 5 |

**What the measure corrects in the plan.**
- *The causes pile up.* The upper bounds counted a function as freed by the stage of its
  first blocker. With every blocker, the middle of the table is lower: stage 4 alone closes
  30 instances, not 89, since a multiplication of a point by a scalar also needs the back
  functions (6) and `square2` (9); stage 1 alone closes 2, since the dispatchers stand in
  front of the arithmetic of scalars, which needs 3 and 6.
- *`square2` weighs more*: the last 124 instances of the target close with it, not 48.
  Every doubling goes through it, so it belongs with the multiplications (the third
  milestone), not after the residue.
- *The milestones hold, and there is one before them.* The operations of the group without
  a multiplication (the addition of points, `decompress`, the compression of Ristretto)
  need stage 2 alone; `compress` is closed today. X25519 needs 1, 2 and the model of
  `zeroize` on `bool` (in 5), as said. The scalars need 1, 3 and 6.
- *Causes the first blocker hid*, now in the stages: `copy_from_slice` (15 instances) and
  the ranges which index an array or a slice (`RangeTo`, `RangeFull`, `RangeFrom`: 13) in
  stage 7; `Iterator::rev` (4) and `from_le_bytes`, `wrapping_add` in stage 3.
- *The residue, itemised* (27 instances of the target): the 15 refusals of the ownership
  discipline; 4 constant tables; 4 escape hatches (`shallow`: `as_radix_2w`,
  `to_radix_2w_size_hint`, `decompress_rfc8032`, the basepoint table); the `Result` of Rust
  as a value, `?` on `Option`; and `read_le_u64_into`, on which 29 instances of the target
  depend: the message of its `assert` (`fmt`), a refusal of the discipline in its loop, a
  slice converted to an array in the body.

**The order this suggests** (to confirm): stage 2 first, since alone it closes 100 instances
of the target and three of the entry points; then 1 with the model of `zeroize` on `bool`
(X25519); then 3 and 6 (the scalars); then 9 with 4, after its spike (the multiplications of
a point by a scalar), and 7 and 8 for those by the base point; 5 and 10 as planned.

**The terms.** 1,451 of the 1,946 deep terms of the crate compile to the IR. With the causes
of the stages gone, in order: 1,465, 1,471, 1,500, 1,694, 1,720, 1,734, 1,779, 1,799, 1,812,
and the last 134 with the methods of the trait clauses (stage 10). Stage 4 counts 249 terms
there: 82 call the lookup tables, and 167 are the functions of the generic API calling one
another and their loops: its mechanism is what they wait for, and they have no instance
before stage 10. The
first blocker hid, in these terms, `Option::map` (24), `Vec::with_capacity` and `collect`
into a vector (12 each), which go with the schemas and the vectors.

**Left for the measure.** What it cannot see: a body which compiles once its blockers are
gone may still be refused by a back end (the 15 ownership refusals of the target are of
bodies which compile), and a call which is a leaf hides what it will call (the 30 instances
of stage 4 call functions whose instances exist only after it).

### Dalek coverage, stage 1: the target (2026-12-18)

The dispatchers on the target compile, at a configuration given to the drivers. The plan had
the dispatch become a node of the AST and the compilers take the configuration; it is done on
the deep side instead, like the unfoldings of `deep_unfold%`: the AST, the IR, the compilers
and their proofs do not change, and nothing new is trusted.

**The dispatchers.** A crate translated for several targets at once has, for a function whose
body differs between the configurations, one function per configuration (`f.«64bit-tables»`,
…) and a dispatcher `f`: `let tgt ← get_target; if tgt = "64bit-tables" then f.«64bit-tables» x
else if … else f.«32bit-notables» x`. `target` is opaque and `get_target` noncomputable: the
deep term of `f` has the leaf `get_target`, its type `String` escaped into the type
environment, and a string literal per configuration; it does not compile, and the drivers
leave it out (not evaluable). Dalek has 15, the public functions whose backend differs:
`&Scalar + &Scalar`, `-`, `*`, `neg`, `*=`, `Scalar::reduce`, `invert`, `invert_batch`,
`invert_batch_alloc`, `div_by_2`, `from_bytes_mod_order_wide`, `&MontgomeryPoint * &Scalar`,
`MontgomeryPoint::mul_base`, `ct_eq` and `mul_bits_be`.

**`#deep_targets crate [t₁, …, tₙ]`** (`Target.lean`). For each dispatcher of the crate (its
deep term is a `bind` of the leaf `@getTarget` and a chain of `ite (eq (var 0) (lit cᵢ))`) and
each configuration `t`: `f.deep_target.«t»`, the branch of `t` (the last one for the
configuration which is not a literal; the configurations listed must be the literals and one
more), elaborated again outside the binder of `tgt` and in the type environment without
`String` (a closed dispatcher has a closed term: what the crate theorem's definitions need);
and `f.deep_target_eq.«t» : target = t → ∀ x, f x = (f.deep_target.«t»).denote (x ::ₑ .nil)`,
proved by `simp` (`get_target_eq`, the hypothesis, `bind_ok`, and `reduceIte` deciding the
literals: the kernel does not decide the equality of two strings by reduction, which is the
first thing tried) and `deep_rfl`. A branch must be a call whose arguments are parameters or
literals (the shape of the translation); a dispatcher whose branches are leaves is reported
and left. `Aeneas.Std.get_target_eq` is new: the body of `get_target` is not exposed to the
modules which import it.

**The drivers** (`#deep_c`, `#deep_l`, `#deep_report`) take `target := "t"`: the term of a
dispatcher is then its term at `t`, under the name of the dispatcher, which its callers call.
They can not tell which functions belong to a configuration: Charon marks the items whose
definition differs between the configurations (the suffix, `PeTarget`), and an item which
exists in some of them only (dalek's 32-bit backend) is not marked. So the output holds the
code of every configuration, with the dispatchers resolved at `t`, and the measure selects the
configuration by name (`skip`), as at stage 0.

**Left: the crate theorem at a configuration.** `#deep_l_theorem` evaluates its checks (the
definitions compile, the names are distinct) with `native_decide`, which needs the table of
the functions to be computable; a crate with a dispatcher has a noncomputable one (the
dispatcher calls `get_target`). The piece the theorem needs is there: the denotation theorems
of the terms at a configuration, under the hypothesis, which the call-site tactic would take
from the context (`l_site`). Running the checks on a table of signatures (as the drivers do),
with the theorem that the compilation only reads the signatures, would lift the restriction.

**Tests.** `Tests/Target.lean`: a crate in the shape of the translation (a dispatcher `inc` on
two configurations, its caller, the noncomputable table); the term of the dispatcher has the
two blockers (the target, the literal); `#deep_targets` gives it a term at each configuration,
the call of its branch in the closed type environment (by `rfl`), which compiles; the
denotation theorems give `inc x = inc_a x` under `target = "a"`; the drivers take the term at
`a` under the name of the dispatcher, and nothing at a configuration without terms.

**On curve25519-dalek** (run S1, at `64bit-tables`). `TargetsDalek.lean`, built in the clone
after the models of `subtle`, specializes 14 dispatchers at the four configurations (56
terms and theorems, four seconds); `mul_bits_be` is left (generic over an iterator, its
branches call functions with trait clauses: stage 4), and `invert_batch` is specialized but
generic (a const parameter: no instance is printed). The C has the 1,341 functions of stage 0,
byte for byte, and 13 more, the dispatchers, each the call of its branch (1,354 of 1,629
instances); the L program likewise (1,409 of 1,629); 1,465 of the 1,946 terms compile to the
IR (14 more). The closure is what stage 0 said of stage 1 alone:

| | C, `64bit-tables` | C, the entry points | L, `64bit-tables` | terms |
|---|---|---|---|---|
| stage 0 | 227 of 649 | 102 of 222 | 231 of 649 | 1,451 of 1,946 |
| stage 1 | 229 of 649 | 102 of 222 | 233 of 649 | 1,465 of 1,946 |

The stage of the target is empty in every measure of the outputs; with it, by stage, the C of
`64bit-tables` closes 229, 329, 335, 365, 401, 468, 490, 525 and 649 instances. What it changes
is what the entry points wait for: the scalars (`from_bytes_mod_order`, `_wide`,
`from_canonical_bytes`, `+`, `-`, `*`, `invert`) need stages 3 and 6 only, X25519
(`mul_clamped`) stages 2 and 5 (the model of `zeroize` on `bool`), and the multiplications by
the base point all of 2 to 9. (The one string literal left at the configuration is the message
of an assertion in `read_le_u64_into`, in the residue.)

**Next:** stage 2, `core::array::from_fn`: alone it closes 100 instances of the target and
three entry points (the addition of points, `decompress`, the compression of Ristretto), and
X25519 with the model of `zeroize` on `bool`.

### Dalek coverage, stage 2: `core::array::from_fn` (2026-12-18)

`&FieldElement51 - &FieldElement51` and `FieldElement51::negate` (64-bit backend) build their
limbs with `core::array::from_fn` at a closure: the call was a leaf, and every function above
them open (212 instances of the target hung on `sub` alone). They compile now, through the
mechanism of the instances of the closed world, with models proved equal to the definition.
With the model of `zeroize` on `bool`, X25519 is closed: the first milestone of the plan.

**The printer** (`ExtractDeep.ml`, `takes_closure`). A function with trait clauses and without a
body called at a closed instance is a function of the closed world of its own,
`f__TYPES__IMPLS` (since the models of `subtle`), but the builtins were not: Aeneas gives them a
Lean definition, which `deep_unfold%` unfolds. The builtins which take a closure (a clause on
`Fn`, `FnMut` or `FnOnce`) are now: their definitions are combinators (`from_fn` is a loop in a
state monad, `Vector.ofFnM` in `StateT`), which do not unfold to calls. The call site passes the
instance to `deep_unfold%`, which tries the unfolding first and falls back on the call of the
instance: the caller compiles, and its denotation theorem is still by `rfl` (the entry of the
instance in the table is the shallow call). The other builtins are as before. On the tests,
only `deep-models.rs` changes, with its new case (`fill`, `from_fn` at a closure: the call is the
instance, and `fill.deep` compiles); the 16 other crates translated with `-deep` give the same
files. On dalek, `Types.lean` and `Funs.lean` are the committed ones byte for byte; `Deep.lean`
gains the two instances (the closures of `sub` and `negate`, five limbs: `core_array_from_fn__
u64_…_sub_closure_5__…_CoreOpsFunctionFnMutTupleUsizeU64`) and their call sites. The instances of
`from_fn` at a generic `N` (`compress_batch`, …) are not closed: generic API, stage 10.

**The models** (`build/dalek-trial/Models.lean`, copied to `Curve25519Dalek/Models.lean`; the
generators import it through `TargetsDalek.lean`).
- `from_fn_five`: `from_fn 5 inst c` is the five calls of `call_mut`, in order, threading the
  state of the closure, then the array, for any closure (by `simp`: `Vector.ofFnM_succ` and the
  laws of `StateT` over `Result`; then the kernel, which matches the projections with the tuple
  patterns and the pushes with the list). `fromFnLimbs` is the deep term of those calls at a
  closure whose `call_mut` is a function of the closed world; each instance is `fromFnLimbs` at
  its `call_mut`, with `deep_eq` (the function of the closed world is the denotation of its
  term) by `from_fn_five` and `deep_rfl`. No assumption: `from_fn` is a definition of Aeneas.
- `zeroize` on `bool`, which the ladder of X25519 calls on its last bit: the repository declares
  it opaque, with the contract that it returns the default value (`RustAx.zeroize`, through
  `zeroize.Zeroize.Blanket.zeroize_eq`). The model is `false`, its theorem by the contract: the
  axioms are the usual three and `RustAx.zeroize`, which is in the trusted base of the
  repository already. The C stores the value; the volatile write of `zeroize`, which keeps a C
  compiler from removing the store, is not modeled.

In the C a model is straight-line code: the five calls, each returning a limb and the state,
then the array literal.

**On curve25519-dalek** (run S2, at `64bit-tables`). The C has the 1,354 functions of stage 1
byte for byte and five more (`sub`, `negate`, the two instances of `from_fn`, `zeroize` on
`bool`): 1,359 of 1,632 instances; the L program 1,414 of 1,632; 1,470 of the 1,949 terms
compile to the IR.

| | C, `64bit-tables` | C, the entry points | L, `64bit-tables` | C, every instance |
|---|---|---|---|---|
| stage 1 | 229 of 649 | 102 of 222 | 233 of 649 | 619 of 1,640 |
| stage 2 | 344 of 651 (52%) | 144 of 229 (62%) | 349 of 651 | 805 of 1,642 (49%) |

Stage 0 said 329 of the target for stage 2 alone; the model of `zeroize` on `bool` (stage 5)
closes the rest. **X25519 is closed**, in C and in L: `MontgomeryPoint::mul_clamped` and its 48
instances (the ladder, `differential_add_and_double`, the field arithmetic). Five of the 19
entry points are closed: X25519, `CompressedEdwardsY::decompress`, `EdwardsPoint::compress`,
`&EdwardsPoint + &EdwardsPoint`, `RistrettoPoint::compress`. The others wait for: stage 7 alone
(Ristretto's `decompress` and `from_uniform_bytes`); stages 3 and 6 (the scalars:
`from_bytes_mod_order`, `_wide`, `from_canonical_bytes`, `+`, `-`, `*`, `invert`); stages 4, 6 and
9 (the multiplications of a point by a scalar); all of 3 to 9 but 5 (those by the base point).

**Next: stages 3 and 6 together.** Alone each closes little (6 and 13 instances of the target),
since the arithmetic of `Scalar52` needs both (`wrapping_sub` and `wrapping_mul` in its loops, the
back function of its `IndexMut`); together they close 73 (417 of 651) and the eight entry points
of the scalars (186 of the 229 reachable from the entry points: 81%). Stage 7 alone closes the two
of Ristretto (+9); stages 9 and 4 then the multiplications of points.

### Dalek coverage, stages 3 and 6: the arithmetic of the scalars (2026-12-18)

The stage 0 measure said that the scalars need the two stages together, and of stage 3 only
the wrapping arithmetic on `u64` (412 of the target against 417 with all of stage 3). The seven
instances between the scalars and closure were all in `Scalar52`: its `IndexMut` (the backward
function of an element, `lambda`), its five callers which bind that function (`closureVar`:
the loops of `add`, `sub`, `conditional_add_l`, `from_bytes`, `from_bytes_wide`), and
`u64::wrapping_sub` and `wrapping_mul` (`sub`, `montgomery_reduce_part1`). Both mechanisms are
general; the rest of stage 3 is left (below).

**Stage 6: the borrow functions** (`Inline.lean`, `#deep_inline crate`; on the deep side, nothing
verified changes). The `IndexMut` of a type wrapping an array is the borrow primitive, wrapped:
`let (x, back) ← Array.index_mut_usize self i; ok (x, fun y => back y)`. It equals the primitive
by the right identity of the monad (`bind_back_eta`: `Result` is an interaction tree, so the law
is a theorem, not a reduction). `#deep_inline` recognizes these functions on their deep terms
(the call of a borrow primitive on the parameters, in order, then the return of the pair, the
backward function possibly eta-expanded as the translation writes it: a strict shape, so that
no proof is attempted which could fail in the kernel) and defines `g.deep_prim`, the call, with
`g.deep_prim_eq`; and, for each term which calls such functions, `c.deep_inline`, the term with
these calls replaced by the calls of the primitives (each call elaborated again, its proofs by
`rfl`), with `c.deep_inline_eq` (the definition of `c` unfolded, the calls rewritten by
`g.deep_prim_eq`, the kernel). The drivers take the variant (`variantOf`: the term at the
configuration for a dispatcher, the inlined term for a caller of a borrow function): the call is
then a borrow, which the compiler, the discipline of phase M and the compiler to L accept as
they are. Tests: `Tests/Inline.lean` (a wrapper and its caller in the shape of the translation;
the term of the caller is refused, `closureVar`, its variant compiles). On dalek: the `IndexMut`
of `Scalar52` and of `Scalar29`, inlined in 12 terms.

**Stage 3: the wrapping arithmetic** (a verified change). `wrapping_add`, `wrapping_sub` and
`wrapping_mul` of Rust's integers are pure, total operations: they are operators of the AST next
to the bitwise ones, `ScalarBitop.wadd`, `wsub`, `wmul`, denoting `UScalar.wrapping_add`, …, so
that the printer's terms are equal to the shallow code by `rfl`. The printer
(`ExtractDeep.ml`) maps to them the builtins `core::num::{T}::wrapping_*` (calls of pure
functions, in `lift`) and the wrapping binary operations of Charon (`Add (OWrap, _)`, …,
printed `Std.U64.wrapping_add`). The compiler to the IR, its proof and the memory semantics are
unchanged (they are generic in the operator). The C printer renders them as the unchecked
arithmetic of the IR already was (in the unsigned type of the width: no signed overflow in the
C). The compiler to L: a pure operation is the operation of L on the words (`bitop`), the
arithmetic normalised to the width (`bitopE`: a mask, or a sign extension), and on the limbs of
a wide scalar the arithmetic with the carries (`bitopL`: `addL`, `subL`, `mulL`); the proof case
of `expr_correct` composes the lemmas of the unchecked semantics, which wraps `+ - *` already
(`scalarWord_add`, `_sub`, `_mul`; `wide_add`, `_sub`, `_mul`; `scalarWord_wrap`, `limbs_bitopL`
are new and short), the bitwise lemmas now taking `op.bitwise`. No `sorry`; the axioms are those
of before. Tests: four functions of the test crate (`wrap_u64`, a product modulo `2^64`;
`wrap_u8`, masked; `wrap_i8`, sign-extended; `wrap_u128`, on the limbs), interpreted in Lean, run
in L (`Tests/L.lean`) and in C (the differential test: 52 checks); and the crates `scalars.rs`
and `demo.rs`, which call `wrapping_add` and `wrapping_sub`: their terms have the operators in
place of leaves, and build.

**On curve25519-dalek** (run S3, at `64bit-tables`). The C has the 1,359 functions of stage 2 byte
for byte and 16 more (1,375 of 1,632 instances; the inlined callers, `montgomery_reduce_part1`,
…); the L program 1,430 of 1,632; 1,486 of the 1,949 terms compile to the IR.

| | C, `64bit-tables` | C, the entry points | L, `64bit-tables` | C, every instance |
|---|---|---|---|---|
| stage 2 | 344 of 651 | 144 of 229 | 349 of 651 | 805 of 1,642 |
| stages 3 and 6 | 413 of 651 (63%) | 185 of 228 (81%) | 419 of 651 | 941 of 1,642 (57%) |

**The scalars are closed**: `Scalar::from_bytes_mod_order`, `from_bytes_mod_order_wide`,
`from_canonical_bytes`, `&Scalar + &Scalar`, `-`, `*`, `Scalar::invert` (the second milestone).
Twelve of the 19 entry points are closed. Left: the multiplications of a point by a scalar
(Edwards and Ristretto: stages 4, 9 and the rest of 6), those by the base point (3 to 9 but 5),
Ristretto's `decompress` and `from_uniform_bytes` (stage 7 alone).

**Left of stage 3**, measured: `to_le_bytes` at five widths, `from_le_bytes`, `usize::min`,
`div_ceil`, `i16::cmp`, `Rev::next` and `Iterator::rev`, `RangeInclusive`, `Range<u32>::next`
(`mul_by_pow_2`), `PartialEq::ne`: alone they close three instances of the target. Left of stage
6: the `closureVar` of `as_radix_2w` and `non_adjacent_form`, which come from the `IndexMut` of
arrays through a range (a sub-slice: stage 7).

**Next**, by the measure (of the target, of the entry points): stage 7 alone closes the two
entry points of Ristretto (422, 188); stage 4 alone the most instances (443, 189); stages 9 and
4 then the rest of 6, the multiplications of points (487, 204: 89% of what the entry points
reach). Stage 4 starts with its spike, `LookupTable<ProjectiveNielsPoint>::select` written as a
model, to see what its body meets in the IR, the discipline and L.

### Dalek coverage, stage 7: the sub-slices (2026-12-18)

The stage 0 measure put stage 7 alone at the two entry points of Ristretto: `decompress`
(through `step_1`) and `from_uniform_bytes`. What they meet is the immutable indexing of an
array by a range (`&bytes[0..32]`, `&s_bytes_check[..]`) and `copy_from_slice` into the mutable
slice of an array (`r_1_bytes.copy_from_slice(…)`, which the translation writes `as_mut_slice`,
the copy, then the backward function). This stage does these; the mutable indexing by a range,
the other ranges and the vectors are left (below).

**A primitive, `sliceIndexRange`** (a verified change). It is `Index::index` on `[T]` at
`SliceIndex<Range<usize>, [T]>`, of signature `[.slice T, Range<usize>] → Result (.slice T)`,
whose implementation is the library's (`core.slice.index.Slice.index` at
`SliceIndexRangeUsizeSlice`): the elements from the start to the end, failing out of bounds.
- The memory semantics (`primM`): on a view `⟨ℓ, off, len⟩`, the view
  `⟨ℓ, off + start, end - start⟩` of the same cell; none out of bounds, where the model fails.
  The discipline (`ownCall`) and the lifetime check treat it as the slice iterators: its value
  has the roots of the slice; it is refused on elements which hold views. `MemCorrect`: the case
  of `callStmt_ok` (the segment of a segment, `Heap.seg_slice`, new in `Mem.lean`), and the
  counts of the cases of the splits elsewhere.
- The C printer: `(slice){ s.ptr + r.f0, r.f1 - r.f0 }`, unchecked like the other fallible
  primitives.
- The compiler to L: `[p + start · k, end - start]` on the words of the slice and of the range
  (`k` the words of an element), no statement. The case of `prim_case` (`CompileLStmt.lean`)
  uses three new lemmas: the model (`slice_index_range_ok`), the representation of a
  sub-slice (`Rep_subslice`), and its footprint, within the slice's (`fpW_subslice`).
  `CompileLOwn` gives it the default of the primitives (the roots of its arguments, no block of
  its own: a sub-slice does not start at the block of the slice, so no store is in place through
  it).

**No primitive for the rest.** The printer writes what the library's definitions are, so the
theorems of the terms stay `rfl`:
- On an array, `&a[i..j]` is the primitive on the array viewed as a slice (`arrayToSlice`):
  `core.array.Array.index (IndexSlice inst) a r` is `inst.index a.to_slice r`.
- `&s[..]` (`SliceIndexRangeFullSlice`) is `ok s`.
- `s.copy_from_slice(src)` is its Lean model, `if s.len = src.len then ok src else fail panic`.
  The backward function of `as_mut_slice` then copies the source into the array, as it copies
  any slice of the length of the array.

The printer (`ExtractDeep.ml`, `range_index`) recognises the calls by the implementations of
their trait arguments. A call node's arguments may now be printed by any printer
(`extract_deep_call_gen`). The other `-deep` test crates regenerate byte for byte.

Tests:
- `tests/src/deep-models.rs`: three functions (`sub_first`, `middle_bytes`, `first_byte`),
  whose theorems the kernel checks.
- The test crate: three hand-written terms (`sub_slice`, `arr_copy_mid`, `arr_full_get`). The
  discipline and the lifetime check accept them; they run in L (`Tests/L.lean`) and in C (the
  differential test: 55 checks).

No `sorry`. The axioms of the theorems of the L crate are those of before, byte for byte;
`execM_of_execU` and `fnM_ok` depend on `propext`, `Classical.choice` and `Quot.sound`.

**On curve25519-dalek** (run S7, at `64bit-tables`):
- The translation of the repository is byte-identical.
- 1,494 of the 1,949 terms compile to the IR, 8 more than S3. 11 more terms and variants
  compile: 1,614 of 2,077 in the report.
- The C has 8 more functions (1,383 of 1,632, clang-clean): `from_uniform_bytes` and
  `decompress::step_1`, at the four configurations. The functions not printed are those of S3
  less these 8. The C of S3 was not kept, so the bodies of the other functions were not compared;
  `c/dalek-S7.c` and `l/dalek-S7.l` are kept for the next stage.
- The L program has 1,438 functions.

| | C, `64bit-tables` | C, the entry points | L, `64bit-tables` | C, every instance |
|---|---|---|---|---|
| stages 3 and 6 | 413 of 651 | 185 of 228 | 419 of 651 | 941 of 1,642 |
| stage 7 | 416 of 651 (63%) | 188 of 228 (82%) | 422 of 651 | 949 of 1,642 (57%) |

**Ristretto's `decompress` and `from_uniform_bytes` are closed**: 14 of the 19 entry points.
Left: the multiplications of a point by a scalar (Edwards and Ristretto), those by the base point
(`mul_base`, `mul_base_clamped`) and the double-base multiplication of the verification.

**Left of stage 7**, measured on the S7 graph, at the target. None of it opens an entry point.
- `RangeTo` and `RangeFrom` on an array (`HalfWidthScalar`): 418 with it. Their models take and
  drop, so they are not the sub-slice by `rfl`: two more primitives, whose cases would be those
  of `sliceIndexRange`.
- The mutable indexing of an array by a range (`IndexMut`: `as_radix_2w`, `non_adjacent_form`,
  `read_le_u64_into`'s callers, the `From` of `HalfWidthScalar`): a borrow of a sub-slice, a new
  `MutIndex`, whose setter writes the slice back at the offset. With the vectors (`deref`,
  `deref_mut`, `with_capacity`, `from_elem`, `is_empty`, `from_iter`, `index_mut` at `..`) and
  `TryFrom<&[T]> for [T; N]` (`read_le_u64_into`), 422.

**Next**, by the measure on the S7 graph (of the target, of the entry points):
- Stage 4 alone: 446, 192.
- Stages 4, 9 and the rest of 6, the multiplications of points: 490, 207.
- With stage 3: 534, 210, which is 92% of what the entry points reach.

Stage 4 starts with its spike, `LookupTable<ProjectiveNielsPoint>::select` written as a model.

### Dalek coverage, stage 4: the instances of the functions with trait clauses (2026-12-18)

At the target, stage 4 kept 91 instances open. Its causes were the `select` of the lookup
tables (`LookupTable<T>`, `NafLookupTable5/8<T>`, `LookupTableRadix32` to `256<T>`) and their
`Default`, at `ProjectiveNielsPoint` and `AffineNielsPoint`, and the blanket `IsIdentity` at
`EdwardsPoint`. A function with trait clauses is not in the closed world. A call to it at
instances goes through `deep_unfold%`, which does not unfold a body with a loop or a branch:
the call was a leaf.

**The printer instantiates the functions of the crate** (`ExtractDeep.ml`; the AST, the IR,
the compilers and their proofs do not change). The printer already named the instances of the
functions without a body (`fun_instances`, stage 2). It now does so for the functions of the
crate with a body, their loops and the bodies of their loops, transitively:
- **The constructor.** From the call sites at closed type, const and trait arguments, an
  instance is a constructor `FunName.f__TYPES__IMPLS` of the closed world. A blanket
  implementation at a type is named with its arguments (`instance_impl_name`). The entry is
  the function at the arguments (`fun _ => fun x … => (f inst … x … : T)`). The call is then
  the call of the instance (`deep_unfold%`, when the definition does not unfold).
- **The body.** The body of the function, with the arguments substituted
  (`PureUtils.subst_visitor`). The calls of the methods of trait instances
  (`TraitMethod (TraitImpl impl args, m)`, after the substitution of the clauses) are resolved
  to the functions the implementations give, at the implementation's arguments
  (`resolve_trait_methods`; for the methods without generic parameters of their own). A
  method of a concrete implementation is then a function of the crate, and a method of a
  blanket implementation an instance in turn. The calls of the body register their instances.
- **The deep term.** `f__TYPES__IMPLS.deep` is printed after the terms of the crate
  (`extract_instances_deep`) with its theorem `f inst … x … = …deep.denote (x ::ₑ …)`, by
  `deep_rfl`: the kernel unfolds the instance structures to their methods. A dry run on a null
  formatter leaves out an instance the printer can not print. A recursive function, or a name
  whose last component is quoted, gets no term.

The drivers take these terms like the others (their names map to the constructors). The
memory discipline, the lifetime check and the compiler to L treat them as functions of the
crate, with summaries of their own.

Tests: `tests/src/deep-models.rs` gets `select_at`, a generic function with a loop which calls
a method of a blanket implementation (`Twice for T: Pick`), at `u32`. Its instance, those of
its loop, of the body of the loop and of `Twice::pick_twice` compile to C (clang-clean) and to
L. The kernel checks their theorems, and `use_select_at` calls the instance. `bump_if` (a
branch) is now its instance too. The regenerated crates `closures.rs` (`call_closure` at its
three closures) and `traits.rs` (`Wrapper<u64>::to_u64`) get instances; the other `-deep` test
crates are unchanged, and `tests/lean` builds.

**On curve25519-dalek** (run S4i, at `64bit-tables`):
- The translation of the repository is byte-identical (it takes 168 s against 90 s).
- 64 instances: the `select` of the eight lookup tables with their loops, the `Default` of
  five, at the points of every configuration, and the blanket `is_identity` at each
  `EdwardsPoint`. All compile to the IR. 144 more terms compile in all: 1,638 of the 2,013.
- The C has 1,547 of 1,696 instances, clang-clean (30,717 lines); the 1,383 functions of S7
  are byte-identical. The discipline refuses 35 (55 at S7): the loops whose body called a
  lookup table, refused for a use after a store, now pass.
- The L program has 1,582 functions; those of S7 are identical.

| | C, `64bit-tables` | C, the entry points | L, `64bit-tables` | C, every instance |
|---|---|---|---|---|
| stage 7 | 416 of 651 | 188 of 228 | 422 of 651 | 949 of 1,642 |
| stage 4 | 476 of 679 (70%) | 207 of 243 (85%) | 482 of 679 | 1,097 of 1,710 (64%) |

The instances add 28 reachable instances at the target (they are new nodes), so the
denominators grow. No entry point closes: the multiplications of points now wait only for
stages 6 and 9 (Edwards and Ristretto times a scalar: three missing instances each, the
`IterMut` of `square2`, the back functions of `as_radix_2w` and `non_adjacent_form`), and
those by the base point and the double-base one for 3, 7 and 8 as well.

**Left of stage 4**: at the target, 2 instances, the functions generic over an iterator
(`VartimePrecomputedStraus::new`, `optional_mixed_multiscalar_mul`, Pippenger). Their
arguments (iterator adapters, closures) have no name in `instance_ty_name`; they are the
multiscalar API, not on an entry point.

**Next**, by the measure on the S4i graph (of the target, of the entry points):
- Stages 9 and the rest of 6, the multiplications of points: 522, 222 (91% of what the entry
  points reach).
- With stage 3: 568, 225.

### Dalek coverage, stage 9: `IterMut`, by replacement terms (2026-12-18)

`square2` of each backend doubles the limbs of a square through an `IterMut`
(`for limb in &mut square { *limb *= 2 }`, and `coeff + coeff` on the 32-bit backend). The
state of the loop holds the composition of the backward functions of the limbs, which the IR
does not have. As the plan proposed, each gets a replacement term rather than loop states with
backward functions in the IR. This settles the plan's open question on replacements: a
hand-written term proved equal to the function, with no assumption. To reconsider if the idiom
shows up elsewhere.

**The mechanism** (`Aeneas/Deep/Replace.lean`; the compilers and their proofs do not change):
- **The replacement.** Next to the generated `f.deep` and `f.deep_eq`, the user writes
  `f.deep_replace` (a deep term of the same type) and `f.deep_replace_eq` (its theorem, the
  statement of `f.deep_eq` with the replacement in place of the generated term).
- **The check.** `#deep_replace f` checks the type of the term and the statement of the
  theorem, then records the replacement as `f.deep_replace_ok` (the theorem, restated from
  `f.deep_eq`). The drivers take a recorded replacement before any other variant (`variantOf`);
  one that is not recorded is not taken. The crate theorem's `l_site` now names the theorem of
  a variant after its term (`f.deep_replace_eq`, `f.deep_inline_eq`), where it took
  `f.deep_eq` for every term.
- **The loop unrolled.** `IterMut.loop_updateBody_eq`, proved by induction on the remaining
  steps: the update loop over an `IterMut` (`IterMut.updateBody g`, the shape
  `iter_mut_update_body` recognises) equals `IterMut.updFrom`. That function applies `g` to the
  elements in order and composes the writes. At a known length `updFrom` unfolds: `simp` then
  proves the function equal to its code written out (the elements read and transformed in
  order, then written with `Array.update`), and `deep_rfl` proves that code equal to the
  replacement.

Tests: `Aeneas/Deep/Tests/Replace.lean` has an array of four words doubled through an
`IterMut`. Its replacement compiles, and the drivers take it under the name of the function. A
replacement whose theorem is about another function is refused (`#guard_msgs`), and the
drivers keep the generated term.

**On curve25519-dalek** (`build/dalek-trial/ReplacementsDalek.lean`, imported by the variants):
- `FieldElement51::square2` and `FieldElement2625::square2` are replaced: 5 limbs doubled by
  `* 2`, and 10 coefficients by `+`. The theorems depend on `propext`, `Classical.choice` and
  `Quot.sound` only.
- Run S9 (no retranslation): the C has the two replacements more (1,549 of 1,696,
  clang-clean), and the other functions are byte-identical to S4i, as is L (1,584).

| | C, `64bit-tables` | C, the entry points | L, `64bit-tables` | C, every instance |
|---|---|---|---|---|
| stage 4 | 476 of 679 | 207 of 243 | 482 of 679 | 1,097 of 1,710 |
| stage 9 | 518 of 679 (76%) | 220 of 241 (91%) | 524 of 679 | 1,266 of 1,710 (74%) |

**The multiplications by a scalar are closed**: `EdwardsPoint * Scalar` and
`RistrettoPoint * Scalar`. 16 of the 19 entry points are closed. The measure had predicted
that these also need the rest of stage 6, but the `closureVar` and `lambda` it counted there
were those of the `square2` loop, which the replacement removes; its loops are no longer
reachable, hence 241 instances reached and not 243.

**Left**, from the last three entry points (`mul_base`, `mul_base_clamped`, and the verification
`vartime_double_scalar_mul_basepoint`):
- `Range<u32>::next` in `mul_by_pow_2` (stage 3).
- `read_le_u64_into`: `TryFrom<&[T]> for [T; N]`, `Result::expect`, the arguments of a panic
  message (stages 7, 8).
- The mutable sub-slices of `as_radix_2w` and `non_adjacent_form` (`IndexMut` through a range,
  the rest of stages 6 and 7), and `usize::div_ceil` (stage 3).
- The constant tables of the base point (`ED25519_BASEPOINT_TABLE`, too long for a deep term:
  the escape hatch; `AFFINE_ODD_MULTIPLES_OF_BASEPOINT`), stage 8.

By the measure on the S9 graph, stage 3 alone gives 564 at the target and 223 at the entry
points, and stages 3, 6, 7 and 8 together close the three: 241 of 241.

### Dalek coverage, the rest of stage 3: primitives indexed by a type (2026-12-18)

On the S9 graph, stage 3 alone was worth 564 at the target (518 before) and 223 at the entry
points (220). Of that, `Range<u32>::next` in `mul_by_pow_2` (the doublings of
`EdwardsPoint::mul_by_pow_2`) gave 43 alone; `usize::min` and `i16::cmp` gave one each. As the
plan asked, the primitives that existed per type are indexed by the type before more are added.

**Primitives indexed by a type** (a verified change):
- **`Range<T>::next`.** `rangeNextUsize` becomes `rangeNext (ty : UScalarTy)`. Its
  implementation is `IteratorRange.next (stepOfU ty)`, `stepOfU` naming the `Step` instance of
  each unsigned type (`StepUsize`, `StepU32`, …), so the theorems stay `rfl`.
- **`Ord::cmp`.** `cmpI8` becomes `cmp (ty : IScalarTy)`, implemented by `cmpOfI`.
- **The compilers.** The compiler to L refuses both at 128 bits (two words per scalar). The C
  printer takes the types of the range and of the option from the type.
- **The proofs.** The proof cases of `prim_case` (`rangeNext`) and `expr_correct` (`cmp`) are
  generalized over the type, with lemmas that hold at every unsigned (signed) type of a word:
  - `scalarWord_u`: the word of an unsigned scalar is its value, at any type;
  - `uscalar_lt_word`: a scalar other than `u128` fits a word;
  - `range_next_step_ok`, `range_next_u_ok`: `next` at any `UScalarStep`;
  - `Rep_range_u`, `Rep_option_u`: the representations of a range and of an option;
  - `cmp_word`: the signed comparison.
- **What is unchanged.** The axioms of the L crate theorems are byte-identical.

**No primitive for `min`.** `x.min(y)` on a scalar type (`core.cmp.impls.Ord'S.min`, pure) is
written as its Lean model, `if y < x then y else x`, when its arguments are variables or literals;
the theorem stays `rfl` (the decidable instances are the same). `max` is not exposed by the
library, so it is left.

**The printer** (`ExtractDeep.ml`) maps `IteratorRange.next` at the `Step` instance of an
unsigned type to `rangeNext` at that type (`range_next_ty`), the `cmp` of `Isize`, `I8` to `I64`
to `cmp`, and `Ord::min` to the `if` (`is_scalar_min`).

Tests:
- The test crate: `range_next_u32` and `cmp_i16`, run in L (sign-extended `i16`, a range up to
  `2^32 - 1`) and in C (57 checks).
- `tests/src/deep-models.rs`: `count_u32` (a loop over `0..n` at `u32`), `cmp_i16` and
  `min_usize`, whose theorems the kernel checks.
- Of the other `-deep` test crates, only `Modinv` changes, with the new name of the primitive.
  `tests/lean` builds, including the modinv end-to-end theorems.

**On curve25519-dalek** (run S3b, retranslated; the translation of the repository is
byte-identical):
- 1,657 terms compile.
- The C has 1,574 of 1,696 instances (25 more, clang-clean); the functions of S9 are
  byte-identical, as are those of L (1,601).
- The discipline refuses 27 (35 at S9).

| | C, `64bit-tables` | C, the entry points | L, `64bit-tables` | C, every instance |
|---|---|---|---|---|
| stage 9 | 518 of 679 | 220 of 241 | 524 of 679 | 1,266 of 1,710 |
| rest of stage 3 | 564 of 679 (83%) | 223 of 241 (92%) | 571 of 679 | 1,447 of 1,710 (84%) |

The measure predicted 564 and 223; no new entry point closes.

**Left of stage 3**: none of these alone closes anything.
- `to_le_bytes` (`u16` to `u128`) and `from_le_bytes`: they keep 10 of the entry points'
  instances open with stages 6 to 8.
- `usize::div_ceil` (`as_radix_2w`).
- `Rev`/`RangeInclusive` (`vartime_triple_base_mul_128_128_256`), whose types have no layout.
- `PartialEq::ne` as a default method.

**Next**: the last three entry points (the multiplications by the base point and the
verification) need, besides `to_le_bytes` and `div_ceil`:
- the mutable sub-slices of `as_radix_2w` and `non_adjacent_form` (stages 6 and 7);
- `read_le_u64_into`: `TryFrom<&[T]> for [T; N]`, `Result::expect`, the arguments of a panic
  message (stages 7 and 8);
- the constant tables of the base point (stage 8).

### Dalek coverage, the last three entry points (2026-12-18)

The three entry points left open after the rest of stage 3 (the multiplications by the base
point, `mul_base` and `mul_base_clamped`, and the verification, `vartime_double_scalar_mul_basepoint`)
needed the mutable sub-slices of `as_radix_2w` and `non_adjacent_form`, `div_ceil`, the
conversions of the scalars to and from bytes, `read_le_u64_into` and the tables of the base
point. All 19 entry points are now closed in C; in L, 16 of them.

**The mutable sub-slices** (stages 6 and 7, a verified change; run S67). `&mut a[i..j]` on an
array (`core.array.Array.index_mut` at `IndexMutSlice` of `SliceIndexRangeUsizeSlice`) is the
primitive `arrayIndexRangeMut`: the sub-slice and the backward function, which writes the slice
back from the start of the range (`List.setSlice!`).
- **The IR.** A new kind of borrow, `MutIndex.arraySubslice`, like `arraySlice` (the array as a
  slice) but at a range; the compiler turns the call of the primitive into this borrow.
- **The memory semantics.** The view of the sub-slice is `.view` of the cell of the array at the
  start of the range, of the length of the range (`borrowM`); `borrow_ok` gains the case, with
  `readSlice_alloc_at` (the slice read at an offset of a cell just allocated) and
  `array_index_range_mut_ok` (the model: `start ≤ end ≤ len`, the elements of the range).
  `Heap.seg_slice` gives the segment of a sub-slice.
- **The C printer** declares the slice from the data of the array at the start of the range;
  its backward function writes back with `memmove`, as many elements as fit.
- **The compiler to L refuses it** (the closure would need a new layout).
- **The printer** (`ExtractDeep.ml`, `is_range_index_mut`) recognises the instance.
- Tests: `arr_sub_set` in the test crate (the discipline and the lifetime check accept it; C);
  `set_middle` in `tests/src/deep-models.rs`, whose theorem the kernel checks.

On dalek, `non_adjacent_form` compiles to C, but nothing closes yet: its callee
`read_le_u64_into` is still open. The previous C and L bodies are byte-identical.

**`div_ceil`, the bytes, the match on a value** (stage 3, a verified change; run S3c).
- **`div_ceil`** is the primitive `divCeil ty` (`UScalar.div_ceil`, Mathlib's ceiling division).
  It cannot be its Lean model written out with `/`, `%` and `+` (`deep_rfl` is a kernel `rfl`,
  and the ceiling division is not definitionally that composition on variables). The C is
  `a / b + (a % b != 0)`.
- **`to_le_bytes` and `from_le_bytes`** on the unsigned types are the pure primitives
  `toLeBytes ty` and `fromLeBytes ty`, whose output (input) is an array of `u8` of the width of
  the type (`bytesOf`, `bytesTy`; `toLeBytesOf` and `fromLeBytesOf` name the functions of each
  type). The C shifts and masks the bytes.
- The compiler to L refuses these three (a division is a call of a routine there; the bytes
  would need lemmas about `BitVec.toLEBytes`).
- **The match on a value.** `match w { 8 => …, _ => … }` on a `usize`, which the translation
  writes `match w.val with | 8 => … | _ => …`, was an escape hatch (`as_radix_2w`,
  `to_radix_2w_size_hint`). It is a new node of the deep terms, `matchVal a n h t e`, one per
  literal, the next one in the default branch of the previous, as Lean's matcher nests its
  tests. Its denotation is the matcher unfolded: a `dite` on `a.val = n`, the branch of the
  literal cast along the equality (`Eq.ndrec_symm`), so the theorem holds by `rfl`. The compiler
  makes it the `if` of the comparison of `a` with the literal; `CompileCorrect.matchVal_ite`
  proves the two equal. The IR is unchanged, so are the C and L backends.
- **The printer** maps `div_ceil` and the bytes (`prim_table`), and the match on a value
  (`plan_deep_match_val`: the literals are natural numbers after
  `update_match_over_isize_usize`).
- Tests: the test crate (`div_ceil_usize`, `le_bytes_u32`, `from_le_u64`, `match_val`: the
  discipline accepts them; C, 62 checks; `match_val` runs in L, the others are refused there);
  `digits_count` and `le_roundtrip` in `tests/src/deep-models.rs`. Two other test crates get
  better terms: `Scalars` (`match_usize`, three literals) and `UintDivOps` (`div_ceil` at every
  width), whose theorems the kernel checks.

On dalek (run S3c, retranslated): `as_radix_2w`, `to_radix_2w_size_hint` and the four
`From<u16..u128> for Scalar` compile to C (6 more functions). The previous bodies are
byte-identical, and the C is clang-clean.

**`read_le_u64_into` and the tables** (stage 8, replacements; run S8). No change to the library.
- **`read_le_u64_into`** (`ReplacementsDalek.lean`). Its loop converts each chunk of eight bytes
  with `TryFrom<&[u8]> for [u8; 8]` then `Result::expect`: the `Result` of Rust as a value, and a
  string message. The replacement of the body of the loop reads the eight bytes one by one
  into an array literal, then `from_le_bytes`. Its theorem: the chunk is the range
  `8 * i .. 8 * i + 8`, of eight bytes when it is taken (`index_range_len`, `usize_add_ok`), and
  the conversion of eight bytes is the array of its bytes (`tryFrom_expect8`). The continuations
  need only agree on the values of a computation which returns or fails
  (`bind_congr_okOrFail`). The function itself formats the message of its assertion (the models
  of `fmt` are unit values) before it panics; the replacement panics. The refusal of the
  discipline in the loop (`useAfterStore`) went with them: the summary of the body was the
  conservative one because the body did not compile.
- **The tables** (`TablesDalek.lean`, written by `GenTables.py` from the translation, in the
  pipeline). The six tables of the base point (`ED25519_BASEPOINT_TABLE`,
  `AFFINE_ODD_MULTIPLES_OF_BASEPOINT`, its `_128` variant, at both backends) bind up to 768
  field elements (`from_limbs`) and then return them in arrays of points. Their generated terms
  are a leaf (a closed term too large) or the escape hatch (too many bindings). The replacement
  is the value as data: arrays, points and literals, without bindings. The theorem has three
  steps:
  - the table is `fromLimbsSeq limbs points`, the calls of `from_limbs` on the list of the
    limbs, then the points (the kernel);
  - the calls are the limbs (`fromLimbsSeq_eq`, by induction on the list);
  - the points of the limbs are the denotation of the data (the kernel).
  Rewriting the 768 calls one by one in the body takes 17 GB, the terms being quadratic in the
  calls. So does a list literal of 768 elements (the list is written with conses). The six tables
  take 87 s and 11 GB in one module.
- The axioms of the replacements are `propext`, `Classical.choice` and `Quot.sound`.

| run | C, `64bit-tables` | C, the entry points | L, `64bit-tables` | L, the entry points | C, every instance | terms |
|---|---|---|---|---|---|---|
| rest of stage 3 (S3b) | 564 of 679 | 223 of 241 | 571 of 679 | 223 of 241 | 1,447 of 1,710 | 1,657 of 2,013 |
| mutable sub-slices (S67) | 564 | 223 | 571 | 223 | 1,447 | 1,658 |
| `div_ceil`, bytes, `matchVal` (S3c) | 569 | 223 | 571 | 223 | 1,452 | 1,664 |
| `read_le_u64_into`, tables (S8) | 607 of 679 (89%) | 241 of 241 (100%) | 576 of 679 | 226 of 241 | 1,528 of 1,710 (89%) | 1,672 of 2,013 |

At each run, the C and L bodies of the run before are byte-identical, the C is clang-clean
(32,089 lines at S8), the translation of the repository is byte-identical, and the axioms of the
theorems of the L crate are those of before. `execM_of_execU` and `fnM_ok` depend on `propext`,
`Classical.choice` and `Quot.sound`. `Aeneas` and `tests/lean` build; `gmake test`
regenerates the other crates as described.

**All 19 entry points are closed in C.**

**Left**:
- In L, three entry points (`mul_base`, `mul_base_clamped`,
  `vartime_double_scalar_mul_basepoint`) wait for what the compiler to L refuses:
  - the borrow of a mutable sub-slice (`as_radix_2w`, `non_adjacent_form`);
  - `fromLeBytes` (the replaced loop of `read_le_u64_into`);
  - `divCeil` (`as_radix_2w`).
- At the target, 72 instances in C, by the measure:
  - schemas (5): 12 alone, the zeroize of arrays;
  - arrays and vectors (7): `split_at_128` with `RangeTo`/`RangeFrom`, `Vec::is_empty`;
  - the residue (8): `EIGHT_TORSION`, a constant left as a leaf; `decompress_rfc8032` with `?`
    on `Option`; the clone of the basepoint table; the batch inversions refused by the
    discipline (`aliasedArgs`); the closures as values;
  - `Rev`/`RangeInclusive` (`vartime_triple_base_mul_128_128_256`).

### Dalek coverage in L: the sub-slices, `div_ceil`, the bytes (2026-12-21)

The compiler to L takes the three constructs it refused (a verified change; run S8L). **All 19
entry points are closed in L too.**
- **`div_ceil`** (`divCeil ty`) is a call of the division routine `__udiv64` and a correction:
  the quotient `q`, plus one when `q * b` is not `a` (`.cmpw .ne`). The routine's contract is
  the `DivOK` of the program, which `prim_case` now takes, as the division does. The model is
  Mathlib's ceiling division (`ceilDiv_eq_div_add`, `div_ceil_word`). Refused at 128 bits.
- **`to_le_bytes`** (`toLeBytes ty`) is a fresh block (`allocTo`) of the bytes of the word, one
  per word of the block, each the masked shift `(x >>> 8i) &&& 255` (`byteL`); **`from_le_bytes`**
  (`fromLeBytes ty`) loads the bytes (`loadWords`) and computes `b₀ + (b₁ + (…) <<< 8) <<< 8`
  (`bytesL`). The proofs go through `BitVec.toLEBytes` and `BitVec.fromLEBytes`
  (`toLEBytes_word`, `fromLEBytes_toNat`, `to_le_bytes_ok`, `from_le_bytes_ok`). Refused at
  128 bits and at `usize` (whose models go through `u64`).
- **The mutable sub-slices** (`MutIndex.arraySubslice`). The backward function of the borrow of
  an array as a slice (`arraySlice`) and that of a sub-slice have the same type, so they share
  a layout: `Layout.size (.back b) = b.size + 2`, the words of the array, the start of the
  sub-slice, and a flag which tells whether it is one. Its representation is `backFn a lo sub`
  (`CompileLCorrect`): `Array.from_slice a` without the flag, the array with the slice written
  from `lo` with it (`List.setSlice!`). The borrows materialize `[a, n, a, 0, 0]` (the whole
  array) and `[a + s·k, e − s, a, s, 1]` (the sub-slice, `fpW_to_subslice`). The application
  tests the flag: without it, the array, or the slice when it has the length of the array (as
  before); with it, a fresh block, a copy of the array (`copy64`), then of
  `min (n − lo) len` elements of the slice at `lo` (`exec_backSub`,
  `array_index_range_mut_back`, `Rep_setSlice_array`). The footprints of a `.back` drop the two
  new words (`ws.dropLast.dropLast`). `BorrowVal` gains a proposition `kp` guarding the
  property of the words a drop leaves, which only the borrows of arrays have (the closure of a
  sub-slice holds a start and a flag).
- Tests (`Tests/L.lean`): `div_ceil` with the division routines (2^64 − 1 among the inputs),
  `le_bytes_u32`, `from_le_u64` and `arr_sub_set` (a sub-slice set and written back) run on
  con-agua's semantics.

| run | C, `64bit-tables` | C, the entry points | L, `64bit-tables` | L, the entry points | L, every instance | terms |
|---|---|---|---|---|---|---|
| `read_le_u64_into`, tables (S8) | 607 of 679 | 241 of 241 | 576 of 679 | 226 of 241 | 1,481 of 1,710 | 1,672 of 2,013 |
| the L support (S8L) | 607 of 679 (89%) | 241 of 241 | 613 of 679 (90%) | 241 of 241 (100%) | 1,551 of 1,710 (90%) | 1,672 of 2,013 |

L: 1,615 of 1,700 functions (S8: 1,608). The C is unchanged (its bodies byte-identical,
clang-clean, 32,089 lines). In L, against run S3c (the last L output kept), 14 new bodies (the six tables, `as_radix_2w`,
`non_adjacent_form`, `to_radix_2w_size_hint`, `read_le_u64_into` and its loop, `From<u16>`,
`From<u32>`, `From<u64>` for `Scalar`), and 4 changed: the `from_uniform_bytes` of Ristretto
(the four configurations), whose borrow `as_mut_slice` now materializes the start and the flag.
The others are byte-identical. No `sorry`; the axioms of the L crate are those of before.

**Left**: at the target, 66 instances in L and 72 in C, by the measure: the zeroize of the
arrays (schemas), `split_at_128` (`RangeTo`/`RangeFrom`), `Vec::is_empty`, the residue
(`EIGHT_TORSION`, `decompress_rfc8032`, the clone of the basepoint table, the batch inversions,
the closures as values), `Rev`/`RangeInclusive`; in L, `From<u128> for Scalar`
(`to_le_bytes` on `u128`).

### The crate theorem of dalek in L (2026-12-21)

The crate theorem (`#deep_l_theorem`, phase L.6) now holds of dalek at the configuration
`64bit-tables`: 1,551 definitions, callees first, are correct in their L program
(`Curve25519Dalek.l_correct`), under the hypotheses `subtle.Models` and
`target = "64bit-tables"`. They are exactly the instances the measure finds closed in L (1,551 of
1,710), the 19 entry points among them.

**Why the former driver did not scale.** It proved the crate in one tactic block (the IR of
each definition computed by the elaborator, a case per definition and per call site), and its
two checks (`l_compiled`, `l_names`, `native_decide`) need the tables of the crate to be
computable: dalek's `FunNames` and `GlobalNames` are not (the dispatchers call `get_target`,
some globals are noncomputable).

**The types of the globals** (a refactor). The terms depend on the types of the globals only,
`GlobalSigs G N` (as on the signatures of the functions, `FunSigs`, since L.5), derived from
`GlobalNames` by `GlobalNames.toGlobalSigs`; `Expr`, the IR and the compilers take it. The
stand-in of the drivers is now a safe `GlobalSigs` table (`CPrint.sigGlobalSigs`, was an
`unsafeCast`). Nothing else changed: the library and the tests build as they were.

**The check** (`CompileLCheck.lean`). A definition is an `SDef`: a `DefInst` on the signatures,
with its key (`DefKey`: a function or a global, at type and const arguments) and whether it
brings the proof of its comparisons. `checkAll` is one Boolean over all the definitions: for
each, its IR (`compile`), its call sites (`Stmt.sitesOK` with `siteOK`: an earlier definition of
the same key, instance, input types, type and name; a pure call consumes nothing), its
compilation to L, the layout of its value, its comparisons (`Stmt.stdB`: only equalities on
words, whose instances need no proof), and the names distinct, none a routine's.
`crate_correct_checked` derives `crate_correct_rec`'s hypotheses from `checkAll` and one
proposition per definition, `SDef.OK`: its model (`ModelOK`: the implementation of its
function or global in the tables at the call sites is the denotation of its term) and, when
it brings it, the proof of its comparisons. The lemmas: `Stmt.callees_of_sitesOK` (structural,
from the obligation of each site, `SiteSpec`), `siteSpec_of_siteOK` (from the correctness of
the earlier definitions and the models), `Stmt.std_of_stdB`, `checkAll_congr` (the check reads
the tables through their signatures: equal signatures, the same check).

**The driver** (`LDriver.lean`, rewritten). `#deep_l_theorem crate target := "t" instances :=
[(f, targs, cargs, term), …]`:
- the definitions: the closed terms compiled by `compileCrate` and not recursive, with a
  denotation theorem (`foo.deep_eq`, `deep_replace_eq`, `deep_inline_eq`,
  `f.deep_target_eq.«t»`), and the instances of generic functions given as closed terms;
  callees first;
- `lSigs`, `lTys`: computable copies of the tables (read off by reduction), and `l_sigs_eq`,
  `l_tys_eq` (a case per constructor, checked by the kernel only);
- the check evaluated by the driver first (`checkWhy`): the definitions which do not pass are
  left out with their callers, those with order comparisons bring their proof;
- `lDef.«name»` and `lDef.«name»_ok` per definition: the model from its denotation theorem (the
  arguments taken apart, `exact`), and the comparisons (the IR by the elaborator, `simp`);
- `l_check` (`native_decide` on the copies, through `checkAll_congr`), `l_ok` (the facts of all,
  a proof term the kernel checks), `l_correct`;
- `lHyps`: the hypotheses of the denotation theorems, gathered.

**On dalek** (`TheoremDalek.lean`; the denotation theorems of the 19 models of `subtle` under
`subtle.Models`, and `CtOption::new` at `Scalar` as a closed term, in `SubtleModels.lean`).
- `#deep_l_theorem Curve25519Dalek target := "64bit-tables" instances := [(FunName.subtle_CtOption_new,
  [Scalar], [], subtle.CtOption.new.deep_scalar)]`: 1,551 definitions; 64 left out by the check,
  all calling a function which does not compile to L (the zeroize of the arrays, `is_empty`,
  `EIGHT_TORSION` and `coset4`, `Rev`/`RangeInclusive`, `Option::filter` in
  `decompress_nist_full`, the clone of the basepoint table, the batch inversions, a loop of
  Pippenger's); 57 bring the proof of their order comparisons. The whole file takes 5 min 20 s
  (the driver's evaluation of the check and `compileCrate`, the definitions and their theorems,
  the `native_decide`).
- Axioms of `l_correct`: `propext`, `Classical.choice`, `Quot.sound`, the `bv_decide` lemmas of the
  compiler (as before), `l_check`'s `native_decide`, and `RustAx.zeroize` (the repository's
  contract of `zeroize`, through the model of `zeroize` on `bool`).
- `mul_clamped_l`: X25519 (`MontgomeryPoint::mul_clamped`), the L function meets its contract
  for the denotation of its term, from `l_correct`.
- `pipeline.sh` runs it last (`theorem-TAG.log`). Run L6D (the whole pipeline after the
  refactor): the C and L outputs byte-identical to S8L, the C clang-clean, the closure unchanged,
  the theorem in 5 min 20 s.

The test crate (`Tests/LCrate.lean`) and modinv (`Modinv/EndToEnd.lean`, 24 definitions,
`inv_mod_l` and `mul_limbs_l` unchanged) go through the new driver; the tactics of
`CompileLAuto` remain for crates stated by hand.

**The program of the theorem is the printed one** (2026-12-21). `l_correct` is about `lProg`,
the program the compiler gives for `lDefs`; the file con-agua compiles was the one `#deep_l`
prints (`compileCrate` on the packaged terms, serialized), and on dalek `lProg` could not even
be evaluated (its tables are noncomputable). Now:
- `sdefsProg` (`CompileLCheck.lean`) is `defsProg` on the signatures (`SDef.fd?`), with
  `sdefsProg_eq_defsProg` and `sdefsProg_congr` (equal signatures, the same program), as
  `checkAll_congr`; `crate_correct_checked` concludes on `sdefsProg`.
- The driver defines `lDefsC`, the definitions at the copies of the tables (the list cast along
  `l_sigs_eq`, `l_tys_eq`), and `lProg := sdefsProg … lDefsC`, which computes; `l_prog_eq` says
  it is the program of the definitions at the tables, and `l_correct` is stated on it. So
  `lProg` evaluates on dalek too (`#eval`, `#guard`, the runs of the semantics).
- `#deep_l_theorem … output := "file"` writes `lProg` as con-agua's text (`LPrint.serProg`, the
  format of `#deep_l`), after the round trip through the parser; and the driver compares
  `lProg` with the program `compileCrate` produces (what `#deep_l` prints): at every name of the
  theorem's program the function is the same text, and it counts the functions of the printed
  program which are not in the theorem (the log).
- On dalek (`TheoremDalek.lean`, `l/dalek-lprog.l`): the 1,551 functions and the 3 routines are
  the functions of `l/dalek.l` at their names; the 64 functions of `l/dalek.l` which are not in
  the theorem are the definitions left out (they call a function which does not compile).
  `pipeline.sh` also checks it at the level of the text: every `fn` line of `l/dalek-lprog.l`
  is a line of `l/dalek.l`. The file the theorem is about can be fed to con-agua as it is.
  Run L6E (the whole pipeline): the C and L outputs byte-identical to S8L, the closure
  unchanged, the theorem and the comparison as above; `tests/lean` builds (modinv's program has
  the 27 functions of the printed one).

**Left**: the definitions which call a function not compiled to L (they follow the coverage);
the recursive definitions (`#deep_l_theorem` leaves them out; their theorems are by hand,
`Tests/LRec.lean`); the instances of generic functions are given by hand as closed terms (one on
dalek); the x86-64 runs of the L program (`l/dalek-lprog.l`); the serialization and con-agua's
parser are trusted (the round trip is checked, not proved).

### Phase K: a verified Clight backend on compcert4lean, the plan (2026-12-22, approved)

A third backend of the IR, after the trusted C printer (phases M) and the verified compiler to
L (phases L): the IR compiled to **Clight**, the first intermediate language of CompCert, as
ported to Lean 4 by [compcert4lean](https://github.com/fanlong/compcert4lean), with a
simulation proof against compcert4lean's Clight semantics. Composed with compcert4lean's own
theorem on the pipeline from Clight to x86-64 Asm, the chain from the Lean model of the Rust to
the assembly AST is one Lean development. Con-agua, Kraken and L leave the chain; CompCert's
optimizations and a standard C toolchain enter it. Decided with the user on 2026-12-22 (the
recommendations below were accepted as they stand).

**compcert4lean, as read on 2026-12-22** (`main` at `0dff26a`, 2026-12-22). A port of
CompCert 3.17 from typed Csyntax to x86-64 Asm: 473k lines of Lean; the frontend passes
(SimplExpr, SimplLocals, Cshmgen, Cminorgen), the whole backend with a Lean register allocator
and its validator; no `sorry`, no `axiom` declaration (to confirm with `#print axioms`). The
entry for us is `Driver.ClightCompiler.transf_clight2_program_correct`: for a Clight program
`p` in the *semantics2* form (the scalars as temporaries, only `fn_vars` get stack blocks) and
`transf_clight2_program … p = .OK tp`, a `backward_simulation (Clight.semantics2 xi p)
(Asm.semantics cfg xi tp)`; Clight's determinacy and receptiveness are proved. `ClightOk.programOk`
and `ClightTy.programTy` are executable checks under which Cshmgen succeeds and its output is
well typed. Clight is CompCert's (`Tint I8/I16/I32/IBool`, `Tlong`, pointers, arrays, composites
with a `composite_env`, `Sloop`/`Sbreak`/`Scontinue`, `Scall`, the builtins `EF_malloc`,
`EF_free`, `EF_memcpy` with fixed semantics); the memory is block-based, the values are
`Vint`/`Vlong`/`Vptr b ofs`, the integers Z-based (`Word bits`). **No 128-bit integers.** The
prototype `leanCompiler` takes Csyntax as JSON from CompCert's OCaml frontend and returns Asm as
JSON to an OCaml bridge which prints it with CompCert's printer (Linux x86-64 only; an opam
switch and a pinned CompCert checkout); the Asm codecs serve a Lean-produced `Asm.program` too.
No Clight pretty-printer in Lean. Toolchain `v4.38.0-rc2` (ours `v4.36.0-rc2`; `v4.36.0` at
`da556c8`, 2026-12-11); 335 commits since September.

**Design.**
- *The source semantics is `execM`* (phases M.1–M.5c), not the functional one: its heap cells,
  views and in-place stores are explicit, `execM_of_execU` relates it to the model under the
  discipline `ownFn` (4.5k lines, done), and the Clight backend mirrors the C printer node for
  node, where `functionText` renders the IR. Two gaps of the M phases close on the way: the
  crate-level `CallOK` (by the fuel induction of `crate_correct_rec`) and the lifetimes
  (sidestepped, below).
- *One CompCert block per heap cell*: cell `ℓ` ↔ block `β ℓ`; `MVal.view ℓ off len` ↔
  `(Vptr (β ℓ) (off · size), Vlong len)`; vectors ↔ `(ptr, len, cap)`; scalars `Vlong`/`Vint`;
  structures and enumerations ↔ composites (`struct {tag; union}`), arrays by value inside them;
  cells allocated with `EF_malloc` (fresh blocks, disjoint for free) and never freed in v1, the
  variables of array type included, so that `lifeFn` need not be proved (Clight frees `fn_vars`
  at return). Later: `fn_vars` for the arrays which do not escape, with the lifetime proof.
- *Code*: IR functions → Clight functions with temporaries for the scalars, pointer and length
  for a view, the results of composite type and the tuples through an out-pointer; a `Result`
  failure → a call of a declared `abort` (never taken on the runs the theorem is about); the
  loops → `Sloop` with the state in temporaries; `switch` → `Sswitch` on the tag; the crate's
  globals → `gvar` initializers (dalek's tables); `Archi.ptr64`, `size_t` as `Tlong`.
- *Theorems*: per definition, at Clight, if the model returns `v` on the arguments then from
  the `Callstate` of the compiled function on values representing the arguments, `star step2`
  reaches a `Returnstate` whose value and memory represent `v` (`RepC`, the analogue of `Rep`),
  for the whole crate by induction on fuel (callees first), with a driver `#deep_clight_theorem`
  built as `#deep_l_theorem` (one native check: the compilation succeeds, `programOk`,
  `programTy`; one model theorem per definition). End to end, for a program with a `main`
  calling an entry point on constants and returning a verdict: `program_behaves
  (Clight.semantics2 xi p) (Terminates E0 r)`, then through `transf_clight2_program_correct` and
  `backward_simulation_same_safe_behavior` the Asm program behaves the same.
- *Coverage*: the C printer's fragment (its discipline accepts 1,378 of 1,433 dalek bodies)
  minus `u128`: the first dalek target is the **32-bit configuration** (`FieldElement2625`,
  `Scalar29`: `u64` products of `u32` limbs); the 64-bit backend waits for a lowering of `u128`
  to pairs with proof (as `CompileLLimbs` for L), stage 4.
- *Toolchain*: compcert4lean pinned at its `main` of 2026-12-22 (`0dff26a`, Lean
  `v4.38.0-rc2`) in a pilot workspace `build/clight-pilot`. The pin at `da556c8` (`v4.36.0`,
  the closest to ours) first chosen does not do: the Clight-level driver theorem
  (`Driver/ClightCompiler.lean`), Clight's determinacy and the checks `ClightOk`/`ClightTy`
  were merged on 2026-12-14/15, on `v4.37.0-rc2`, and the pipeline before them took Flocq
  certificates as instance arguments. The spike needs no Aeneas; `backends/lean`
  (`v4.36.0-rc2`) joins the workspace at stage 1, when the two toolchains are aligned.
- *First milestone*: the Clight-level theorem and a trusted Clight-to-C text printer (runs with
  `clang` here); the Asm-level composition and the bridge (Linux x86-64, in a container) as a
  spike in stage 0 and the artifact of stage 3.

**Stages.**

| | Deliverable | Estimate |
|---|---|---|
| 0 | Spike: the pilot workspace; the dependency built (time, memory); hand-written Clight for modinv's `mul_mod`/`inv_mod` through `transf_clight2_program` in Lean (`#eval` to Asm), `programOk`/`programTy` on it; a small Lean Clight→C text printer, run with `clang`; the Asm printed via the bridge in a linux/amd64 container and run; `#print axioms` of the driver theorem | 1–2 weeks |
| 1 | The generator `compileClight` (IR → `Clight.program`, ~2k lines, mirroring `CPrint`), `main` wrappers, differential tests (modinv samples; dalek 32-bit: X25519 vectors, compress/decompress round trips) against Lean values, through both routes | 3–4 weeks |
| 2 | The proof: the integer bridge (`UScalar`/`BitVec` ↔ `Word`), `RepC` and the block map, the expression lemmas (`eval_expr`), one simulation lemma per `execM` node, the calls and the crate induction (closing `CallOK`), the function and crate theorems, the driver, the behavior composition with `transf_clight2_program_correct` | 2–3 months |
| 3 | Dalek 32-bit end to end: the pipeline run, the Asm artifact, the corollaries per entry point | 1–2 weeks |
| 4 | `u128` as pairs with proof (the 64-bit backend); `EF_free` for the growth of vectors; `fn_vars` with lifetimes; the trusted C printer retired or kept as a debugging view | 1–2 months |

**Trust after this**: Aeneas/Charon and Lean's kernel as before; compcert4lean's faithfulness to
CompCert's semantics (the Asm semantics is the specification at the bottom); CompCert's OCaml
Asm printer, the assembler and the linker; the C harness; one `native_decide` for the check.

**Risks**: tracking compcert4lean's toolchain (bumped three times in December) or pinning a
commit of a fast-moving repository; the first build of the dependency (the driver theorem
imports the whole backend); the relational small-step semantics (every statement lemma a `star`
construction: a lemma library once per shape we emit, as con-agua's `Step.lean`); Z-based
integers against our `BitVec`s (a bridge library, as `CompileLScalars`); the dalek 64-bit backend
waits for stage 4; x86-64 only (ARM would be the C-text route through stock `ccomp`, trusting
its parser).

### Phase K, stage 0: the spike (2026-12-22)

`build/clight-pilot`, a Lake workspace on compcert4lean's `main` (`0dff26a`, Lean `v4.38.0-rc2`),
no other dependency. `ClightPilot/Spike.lean`, `ClightPilot/PrintC.lean`.

- **The dependency builds in 4 min 38 s** here (1,276 modules, 27 CPU minutes), not hours.
- **The axioms.** `#print axioms Driver.Compiler.transf_clight2_program_correct`: `propext`,
  `Classical.choice`, `Quot.sound`. No `sorry`, nothing native.
- **A hand-written Clight program in the semantics2 form** (the scalars as temporaries, no
  `fn_vars`): `P`, `mul_mod`, `pow_mod` (a loop), `inv_mod` on 64-bit words, `to_limbs` and
  `of_limbs` (four words allocated by `malloc`, stored and read through `p + i` on a `u64*`), and
  a `main` returning `0` on two samples of modinv and the round trip of the limbs. It passes
  `ClightOk.programOk` and `ClightTy.programTy` (so Cshmgen succeeds and the Cminor is well
  typed), and `transf_clight2_program` at `-O0` (the prototype's oracles: `cfg`, `selectionFor`,
  `inlineCfg`, `Allocator.regalloc cfg .empty`, `enumeration`) gives an x86-64 Asm program of 8
  definitions and 143 instructions, in 2 s. Its JSON for the OCaml bridge (`enc_AProgram`,
  5.9 kB) is `out/spike.asm.json`.
- **What a program must declare.** The instruction selection (`Selection.get_helpers`, through
  `SplitLong`) requires the 15 runtime helpers of the 64-bit operations (`__compcert_i64_dtos` …
  `__compcert_i64_smulh`) as `EF_runtime` externals, by name and signature, used or not (the C
  frontend adds them to every program; the unused ones are dropped later). `malloc` is the
  external `EF_malloc` with the parameter type `u64` (`Xsize_t` is `Xlong` at `ptr64`) and any
  pointer result type: `Scall` of it, not `Sbuiltin`.
- **The C text** (`PrintC`, trusted: types, expressions, statements, `Sloop body Sskip` as
  `while (1)`, the library builtins and the helpers from the headers) compiles with `clang` here
  and the executable returns `0`.
- **The bridge (2026-12-23).** Docker Desktop is installed here after all (with Rosetta), so
  the Linux x86-64 route runs in a container: `build/clight-pilot/bridge/Dockerfile` builds
  CompCert 3.17 at compcert4lean's pinned revision on the Coq 8.20.1 / OCaml 4.14.2 base image
  (2.5 minutes for the proofs under Rosetta) and compcert4lean's OCaml bridge against it, as its
  `scripts/prototype.py` does (`COMPCERT_CONFIG` must point at `compcert.ini`). `bridge/run.sh`
  wraps the spike's Asm JSON in the interchange header (`compcert4lean-prototype-v3`,
  `x86_64-linux-sysv-O0`), asks the bridge's `print_named` operation for the assembly (every
  symbol needs a name: `out/spike.names.json`, the runtime helpers and `malloc` by their own
  names), links it with `runtime/libcompcert.a` and runs it: `spike-x86` exits 0. Stage 0 is
  complete. The toolchains are aligned since the bump of the same day (above): stage 1.
- Lessons: Lean's core `Int64.repr` and `Int.repr` shadow compcert4lean's (qualify them);
  `fundef` is ambiguous between `Ctypes.fundef` and `Clight.fundef` (use the latter); Z is the
  inductive `Numbers.BinNums.Z` everywhere (`zOfInt`, `intOfZ`); a Coq string is `String.string`
  of bytes (`PrintC.rocqStr`, `rocqOfString`).

### Rebase on main, Lean 4.38, Charon at main's pin (2026-12-23)

- **Rebase.** The 62 commits of `alix/deep_extract` replayed on `origin/main` (`6aaefc2b`); the
  conflicts were the generated tests (main's versions kept, regenerated below) and three
  markdown files (both sides kept).
- **Lean `v4.38.0-rc2`, Mathlib `v4.38.0-rc2`** (main is on 4.36.0; compcert4lean's pin needs
  4.38, phase K stage 1). Breakages met: `partial_fixpoint`'s `fixpoint_induct` and
  `partial_correctness` take an approximation hypothesis (`rel f' f`) in their steps (the
  tactic `DspecInduction` clears it; `loopU_of_loop`, `MemCorrect`, `CompileLInPlace`, the
  tests); `native_decide` needs `trustEvalAsAxioms` (both lakefiles; `set_option` in the files
  run by `lake env lean`, `TheoremDalek.lean`), and `#print axioms` then lists each native
  evaluation as its own axiom; `#print axioms` of a theorem with imported dependencies runs
  `lake collect-axioms`, which cannot parse hygienic names, so Mathlib's deprecated
  `irreducible_def` (its hygienic `wrapped`) is replaced in `Std/Scalar/Core.lean` by
  `@[irreducible] def` and explicit `_def` lemmas; `Environment.constants.find!` is gone; one
  `grind` regression (`Nat.isPowerOfTwo'_iff`) and the `Hashmap` test's goals after
  `split_conjs <;> try grind` changed.
- **Charon `bea3fcc2`** (main's pin, release build): the item maps of the crate hold
  `(decl, not_translated) result` (the deep printer reads globals through
  `GAstUtils.GlobalDecls`). All 125 tests regenerate; the only changes are `Closures.lean`
  (its `-deep` output, absent from main's copy) and `UintDivOps.lean` (three more external
  types in its deep table). `tests/lean` builds.
- **The dalek trial** retranslated under the new Charon and rebuilt on 4.38: the same numbers
  as before (1,800 / 2,150 deep terms, C 1,590 / 1,700, L 1,615 / 1,700, all 19 entry points
  closed, the crate theorem with 1,551 definitions). Two gotchas: the trial project's
  `.lake/packages` is a symlink to Aeneas's, so `lake update` there must not run (it checks the
  shared packages out at EllipticCurve's old revisions; its manifest is written by hand from
  Aeneas's, Mathlib required first); and the basepoint tables exceed the
  `set_option maxRecDepth 2048` Aeneas prints at the top of each file (`-max-recdepth`, which
  overrides any lakefile value), so the translation passes `-max-recdepth 1000000`. Upstream
  dalek will need the same (or a larger default in Aeneas) when it moves to 4.38.

### Phase K, stage 1: the generator (2026-12-23)

The generator `compileClight` of the plan, as `build/clight-pilot/ClightPilot/Gen.lean`, with its
driver and the differential tests through both routes; the estimate was 3–4 weeks.

- **The workspace.** The pilot requires `backends/lean` and the dalek trial project
  (`build/dalek-trial/curve25519-dalek/…/lean`) by path, with its own `.lake/packages` (the deep
  terms of modinv as a fixture, `ClightPilot/Fixtures/Modinv.lean`).
- **The generator** mirrors `CPrint` node for node, rendering `Stmt.execM` on a body which passes
  `Mem.ownFn` and `Mem.lifeFn`, in the semantics2 form: the scalars are temporaries (the
  operations at C's promoted type, cast back for the narrow types; CompCert's arithmetic wraps);
  **every composite value is a pointer to a block allocated with `EF_malloc` and never freed**
  (an array `struct { T data[n]; }`, a slice `{ T *ptr; u64 len; }`, a vector with `cap`, a tuple
  of fields, an enumeration `{ u32 tag; struct v0; struct v1; … }` with the payloads inline, a
  `ControlFlow` `{ tag; cont; done; }`), the composite members by pointer; a cell of the memory
  semantics is a block written through the views only, every other block is never written after
  its construction, so that binding shares it and arrays are copied on binding and on reading a
  variable, as `Mem.bindVar`/`evalM` do; the operands are evaluated into temporaries in order,
  every load is a `Sset`; `arrayToSlice`/`into_iter` on an array variable view its cell in place
  (`primM`'s `ent`); the globals are nullary functions; `fail` calls `abort`; the 15 runtime
  helpers, `malloc` and `abort` are declared; a callee without a body is declared `EF_external`
  (the pipeline's `Unusedglob` drops it; the C text stubs it with `abort()`).
- **The driver** `#deep_clight "path" crate [target := …] [entries := …] [checks := …]
  [closure := …]` (`Driver.lean`, as `#deep_c`): generates the instances reachable from the
  closed functions (`Gen.genProgram`), adds a `main` running the checks (`Gen.withMain`: values
  built and compared from the Clight types and the composites, `TVal`: scalars, arrays, tuples
  and structures by fields, the result of an earlier check at a path of members), runs
  `ClightOk.programOk` and `ClightTy.programTy` and `transf_clight2_program` (`Pipeline.lean`),
  writes `path.c` (`PrintC`, now with the composites), `path.asm.json` and `path.names.json`.
  `run-c.sh NAME` compiles and runs the C text here; `bridge/run.sh NAME` prints, links and runs
  the Asm in the container. `main` returns the number of failed checks.
- **Modinv**: 24 / 24 functions, the 12 checks of `Modinv/C/harness.c` pass on both routes.
- **Dalek at `32bit-tables`** (`ClightPilot/Dalek.lean`): 1,568 / 1,700 instances generated
  (the rest: closures as values, the 128-bit scalars of the 64-bit backend), the 19 entry points
  of the trial all closed (239 of 239 instances of their call trees; `closure :=` and
  `#deep_closure` at the 32-bit roots); the checks pass on both routes: X25519 on the four
  computations of RFC 7748 §6.1 (`mul_clamped`, and `mul_base_clamped`), and
  `decompress`/`compress` of the Ed25519 base point. The whole run (generation, the checks, the
  pipeline to 117 Asm definitions after `Unusedglob`) takes 87 s in the interpreter; the Asm
  prints to 37k lines, the C to 126k.
- Not done: vectors are rendered but untested (dalek's entry points use none); the dalek checks
  are the vectors of the RFC, not values computed by the Lean model (the model's externals are
  axiomatized, so `#eval` of it is not available); the generated C is not meant to be read.
- Lean 4.38 gotcha met: a comma followed by a newline inside a structure instance is a parse
  error (fields on one line, or separated by newlines without commas).
