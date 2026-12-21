# The deep embedding and the compilers: state of play

*2026-12-10. Details: `PLAN-compiler.md` (design and dated logs), `documentation/deep-embedding.md`
(user documentation), `tests/lean/Modinv/EndToEnd.lean` (a worked example, from the Rust to L in
one file, each step with its output and its theorem) and `tests/lean/Modinv/Example.lean` (the
same crate to the IR and to C).*

## The pipeline

```
                                  ┌──────────────┐
                             ┌───▶│ shallow Lean │  f : args → Result τ
                             │    │  (the model) │
                             │    └──────────────┘
  ┌──────┐   aeneas -deep    │            ▲
  │ Rust │───────────────────┤            │  f.deep_eq : f = f.deep.denote   (rfl)
  └──────┘                   │            ▼
                             │    ┌──────────────┐           ┌──────┐  CPrint (trusted)  ┌───┐
                             └───▶│  deep terms  │──Compile─▶│  IR  │───────────────────▶│ C │
                                  │    f.deep    │ (verified)│      │                    └───┘
                                  └──────────────┘           └──────┘  CompileL (verified) ┌───┐  con-agua  ┌─────┐
                                                                  └───────────────────────▶│ L │───────────▶│ x64 │
                                                                                           └───┘ (verified) └─────┘
```

1. **Deep terms** (`aeneas -backend lean -deep`, `Aeneas/Deep/Basic.lean`). Every translated
   function `f` also gets a first-order AST `f.deep` over the *closed world* of the crate
   (tables of its types, functions, globals and primitives) and a theorem `f.deep_eq :
   f = f.deep.denote`, proved by `rfl`. The denotation is the semantic reference; the escape
   hatches `leaf`/`shallow` keep the theorems total on terms the AST cannot express.
2. **The IR** (`IR.lean`): a C-shaped language of statements over flattened values, with a
   checked semantics `Stmt.exec` (Rust's model, overflow and panics as errors) and an
   unchecked one `Stmt.execU` (`Unchecked.lean`: wrapping arithmetic, UB as `none`).
3. **The compiler to the IR** (`Compile.lean`, `CompileCorrect.lean`), verified:
   `compile_correct : compile e = ok s → s.exec = e.denote`, and `compile_execU`: when the
   model returns a value, the unchecked run returns it. `execU` is the contract shared by the
   two back ends below.
4. **The C printer** (`CPrint.lean`, `CDriver.lean`, `#deep_c`; `#deep_l` prints L), *trusted*, checked by
   differential testing against Lean's values (`Aeneas/Deep/Tests/C/run.sh`). It stores in
   place through slices and vectors, and **the in-place stores have a model and a theorem**
   (phase M, `Mem.lean`, `MemExec.lean`, `MemOwn.lean`, `MemCorrect.lean`): `Stmt.execM` is
   `execU` over a heap of buffers, with the slices, vectors and slice iterators as views and
   the stores through them in place, and `Mem.execM_of_execU` proves that on a body which
   passes an ownership discipline (`Mem.ownFn`, a total function), a run of `execU` which
   returns a value is a run of `execM` which returns a memory value reading back to it.
   `Mem.fnM_ok` is the same for a function, with its summary: the arguments it may store
   into, those its value may refer to. The printer renders `execM` and runs the discipline on
   every body (phase M.4); what it is trusted for is the correspondence between the heap of
   `execM` and the memory of the C, with two checks of its own: the lifetime of the C locals
   (`MemLife.lean`, not proved) and the types whose values the model holds by value (no view
   inside an array; a structure holds the views of its fields, phase M.5, the buffer of a
   vector or of a slice those of its elements, phase M.5b, and a generic function is checked
   at each instance, where a type parameter may hold views, phase M.5c). Not a theorem yet:
   the contract of a callee across the
   crate. `Own.lean` is the former, unproved check (phase M.0), kept for comparison.
5. **The compiler to L** (`CompileL.lean`), *verified* against the vendored semantics of
   the language L of [con-agua](https://github.com/leanprover/con-agua), a verified
   compiler to x64 (`Aeneas/Deep/L/`, `scripts/check-vendored-l.sh`). Containers live in
   an arena (a bump allocator, value semantics by copying). The proofs
   (`CompileL{Correct,Scalars,Limbs,Run,Prim,Foot,Expr,Ops,Stmt,InPlace,Div,Crate,Rec}.lean`, `IRFree.lean`, ≈ 21,000 lines, no
   `sorry`) give `fn_correctU` (the compiler from the IR to L alone), `fn_correct` and `crate_correct` (the two compilers composed; all stated below), and `crate_correct_rec` with recursive
   instances (by fixpoint induction, `rec_inst_correct`, `group_correct`): for a crate compiled to `prog`, if
   `f args = ok v` then, in any arena with enough free words (a bound fixed by `args`),
   some fuel runs the L function `f` on words representing `args` to words representing
   `v`, the memory only extended (nothing below the arena's old top written). Composed with con-agua's own theorem, this reaches the x64 code; what stays
   trusted is con-agua's trust base (the x64 semantics, the assembler, the harness), the
   vendoring diff, and what every Aeneas proof already trusts.

## Compiler correctness theorems to IR

Both are about the IR compiled from a deep term `e` (`compile e = ok s`), and differ by the
semantics of the IR they talk about.

```lean
theorem compile_correct {Γ : List (Ty N)} {τ : Ty N} (e : Expr N F G σ Γ τ)
    (s : Stmt N F G σ Γ τ) (h : compile e = .ok s) (env : Env N σ Γ) :
    s.exec env = e.denote env

theorem compile_execU {Γ : List (Ty N)} {τ : Ty N} (e : Expr N F G σ Γ (.result τ))
    (s : Stmt N F G σ Γ (.result τ)) (h : compile e = .ok s) (env : Env N σ Γ) (v : τ.denote σ)
    (hv : e.denote env = .ok v) : s.execU env = some v
```

- `compile_correct` is the **checked** semantics, `Stmt.exec`: Rust's model, in the `Result`
  monad, where an overflow or an index out of bounds fails exactly as the translated function
  does. It is an *equation* with no hypothesis, in both directions: the IR fails when the model
  fails, returns what it returns, diverges when it diverges. It is the theorem of the compiler
  proper.
- `compile_execU` is the **unchecked** semantics, `Stmt.execU : Option`: wrapping arithmetic,
  no overflow checks, undefined behaviour as `none`. This is what the generated C and the L
  program actually compute. It is an *implication*, one direction only: on a run where the
  model returns a value, the unchecked run returns the same value. On a run where the model
  fails nothing is said, since the C or L code does not check anything and may return garbage.
  It follows from `compile_correct` and `execU_of_exec_ok`: a checked run that returns is an
  unchecked run that returns the same, since the checks it passed are exactly the ones the
  unchecked semantics skips.

So the correctness of the generated code is conditional on the model returning, which is what
a specification of the Rust function proves under its precondition. `compile_execU` is the contract
of both back ends: the C printer renders `execU` (trusted), the L compiler is proved against it.

## Compiler correctness theorem from the IR to L

The compiler to L (`CompileL.lean`) starts from the IR, and its theorem is about the IR
alone: the L program, run by the vendored semantics of L (`L.run`,
`Aeneas/Deep/L/Semantics.lean`, the one of con-agua), simulates the *unchecked* semantics of
the IR, `Stmt.execU`. There is no deep term and no model in it: those come with the
composition of the two compilers, in the next section. It is a contract, which says what it is
for an L function to compute a partial function, and one theorem (`CompileLCrate.lean`; no
`sorry`). The statements below are those of the sources, with their line breaks moved to make
room for the comments.

Throughout, `prog` is the L program, `R` and `C` are the type and const-generic arguments of
the instance of the function, and `W₀` gives the representation of the values of the type
parameters (`WEnv.closed` for a closed crate).

**The contract.**

```lean
/-- The L function `name` of `prog` computes the partial function `run` -/
def CalleeOKU {inputs : List (Ty N)} {τ : Ty N} (name : String)
    -- the summary of the function (phase L.5): the array parameters it *consumes* (it stores
    -- into their blocks in place) and the positions of its result which *own* their block;
    -- with the empty summary the three conditions on it below are void
    (sm : Summ)
    (run : Env N (W₀.instW R C).env inputs → Option (τ.denote (W₀.instW R C).env)) : Prop :=
  -- the types of the parameters and of the result have layouts (the function was compiled)
  ∃ ls l, layoutsAt (layoutF (maxDepth - 1)) (substs R C inputs) = .ok ls ∧
    layoutAt (layoutF (maxDepth - 1)) (subst R C τ) = .ok l ∧
    -- on any arguments `xs` on which `run` has a value `v` (where it has none, nothing is said
    -- of the L function)
    ∀ (xs : Env N (W₀.instW R C).env inputs) (v : τ.denote (W₀.instW R C).env),
      run xs = some v →
      -- there is a number of words `Nb`, which depends on `xs` and `v` only, such that
      ∃ Nb, ∀ (fr : Nat → Prop) (mem : L.Mem) (ws : List L.Word),
      -- in any memory whose arena is well formed (the containers live in a word array of the
      -- memory, below a global `TOP`: a bump allocator),
      ArenaOK mem →
      -- for any frame `fr`, a set of addresses of the arena (the blocks the caller keeps),
      (∀ a, fr a → a < top mem) →
      -- on any words `ws` which represent `xs` in `mem` and do not point into `fr`. A scalar
      -- is a word (a 128-bit one two), a tuple or a structure the words of its fields, an
      -- enumeration its tag and the fields of its variant, an array the offset of its block
      -- in the arena, which holds its elements, a slice or a vector the offset and the length.
      RepEnvF (W₀.instW R C) fr mem ls inputs xs ws →
      -- the caller owning the blocks of the consumed parameters,
      ArgsOwned mem (.tuple ls) ws (outP (consumedPos ls sm.consumed)) →
      -- and the arena having `Nb` free words:
      Nb ≤ free mem →
      -- some fuel `n` runs the function to words `ws'` and a memory `mem'` (no bound on the
      -- fuel is given),
      ∃ n mem' ws', L.run prog n name ws mem = .ok (ws', mem') ∧
        -- the memory is only extended: the same outside the arena, and below the old `TOP`
        -- only the consumed blocks are written (nothing, with the empty summary: `MemExt`),
        MemExtW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) mem mem' ∧
        -- by `Nb` words at most,
        top mem' ≤ top mem + Nb ∧
        -- `ws'` represent `v` in `mem'` and do not point into the frame either (what lets a
        -- caller keep its own blocks apart from those a call returns),
        RepF (W₀.instW R C) fr mem' l τ v ws' ∧
        -- and the result owns the positions of the summary, in the consumed blocks or in
        -- fresh ones
        OutW (ownW (.tuple ls) ws (outP (consumedPos ls sm.consumed))) (top mem) mem' l ws' sm.owned
```

**The theorem.**

```lean
-- In a section with:
--   (hW : W₀.mono)                          the representation of the type parameters is stable
--                                           when the memory is extended (true of `WEnv.closed`)
--   (hal : AllocOK prog)                    the program holds the allocation routine
--   (hplat : System.Platform.numBits = 64)  `usize` is 64 bits

/-- The L function compiled from a statement of the IR computes the value of the unchecked
semantics of the statement, whenever it has one -/
theorem fn_correctU
    -- the two division routines of the program are correct (`DivIn.divOK` proves it of the
    -- ones the compiler emits: a binary long division)
    (hdiv : DivOK prog)
    -- the summaries of the functions of the crate
    (summ : Summs) {Γ : List (Ty N)} {τ : Ty N}
    -- a statement of the IR, the body of the function
    (s : Stmt N F G (W₀.instW R C).env Γ τ)
    -- its comparisons are the standard ones (the nodes of the IR carry their instances; the L
    -- code compares words)
    (hstd : s.std)
    -- at every call site of `s`, the callee meets its contract for the function the table of
    -- the crate gives it, which is what a call means in the IR
    (hcal : s.callees W₀ R C prog summ)
    -- `s` compiles to the L function `fd`,
    (fd : L.FunDecl) (insts : List (String × List (Ty N) × List CArg)) (out : Out) (name : String)
    (hfn : compileFn summ name (subst R C) (substCArg C) s = .ok (fd, insts, out))
    -- which is the function of the program at `name`,
    (hlook : prog.lookup name = some fd)
    -- and the type of its value has a layout (`hfn`, `hlook`, `hl` are computations)
    (l : Layout) (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C τ.value) = .ok l) :
    -- then the function `name` of the program computes `s.execU`: wrapping arithmetic, `none`
    -- where the behaviour is undefined
    CalleeOKU W₀ R C prog (τ := τ.value) name (summ name) s.execU
```

**What it rests on.** `fn_correctU` depends on `propext`, `Classical.choice` and
`Quot.sound`, and on the axioms of `bv_decide` (the bit-vector lemmas of the scalar
operations, whose certificates the compiled checker verifies). The semantics `L.run` is a copy
of con-agua's (`scripts/check-vendored-l.sh` checks the vendoring): con-agua's own theorem
carries a run of `L.run` to the x64 code it emits, with its trust base (the x64 semantics, the
assembler, the harness). The theorem is about one function, its callees correct: the driver
which compiles a whole crate (`compileCrate`, what `#deep_l` runs) is not in it.

## Both compilers composed: from the deep terms to L

`compile_correct` (the deep terms to the IR) and `fn_correctU` (the IR to L) compose into
theorems on the *model*: the L function computes the denotation of the deep term, which is the
translated Rust function (`f.deep_eq : f = f.deep.denote`). For a function, then for a crate,
then instantiated on a crate with nothing left to prove (`CompileLCrate.lean`,
`CompileLRec.lean`, `LDriver.lean`).

The contract becomes one for a model in `Result`: `CalleeOKR name sm impl` is `CalleeOKU`
above with `Option.ofResult (impl xs) = some v`, the model returns `v`, in place of
`run xs = some v`. As `compile_execU`, it is an implication in one direction: where the model
fails, nothing is said of the L function; and the run of the L function terminates because
the model does.

**A function.**

```lean
/-- The L function compiled from a deep term computes the denotation of the term -/
theorem fn_correct (hdiv : DivOK prog) (summ : Summs) {Γ : List (Ty N)} {τ : Ty N}
    -- a deep term in `Result`, and the IR the first compiler gives for it
    (e : Expr N F G (W₀.instW R C).env Γ (.result τ)) (s : Stmt N F G (W₀.instW R C).env Γ (.result τ))
    (hc : compile e = .ok s)
    -- the hypotheses of `fn_correctU` on `s`: the second compiler gives the function of the
    -- program at `name` for it
    (hstd : s.std) (hcal : s.callees W₀ R C prog summ) (fd : L.FunDecl)
    (insts : List (String × List (Ty N) × List CArg)) (out : Out) (name : String)
    (hfn : compileFn summ name (subst R C) (substCArg C) s = .ok (fd, insts, out))
    (hlook : prog.lookup name = some fd) (l : Layout)
    (hl : layoutAt (layoutF (maxDepth - 1)) (subst R C τ) = .ok l) :
    -- then the function `name` of the program computes the denotation of the term
    CalleeOKR W₀ R C prog name (summ name) (fun xs => e.denote xs)

-- The proof is `fn_correctU` on `s`, and the theorem of the first compiler: a value of the term
-- is a value of the checked semantics of its IR (`compile_correct`), hence of the unchecked one
-- (`Stmt.execU_of_exec`). The composition loses something: `fn_correctU` also holds on the runs
-- where the checked semantics fails and the unchecked one returns (an overflow which wraps).
```

**A crate.**

```lean
/-- The instances of the functions of a crate, listed callees first, all compute their model
(by induction along the list, `fn_correct` on each) -/
theorem crate_correct (hdiv : DivOK prog) (summ : Summs)
    -- the instances: a name, type and const-generic arguments, a deep term in `Result`
    (insts : List (Inst (F := F) (G := G) W₀))
    -- each is compiled into the program (the hypotheses `hc`, `hstd`, `hfn`, `hlook`, `hl` of
    -- `fn_correct`)
    (hok : ∀ I ∈ insts, InstOK W₀ prog summ I)
    -- the callees of the instance `i` meet their contract, *given that the instances before it
    -- do*. This is what is left to the user. It holds because the function the table of the
    -- crate gives a callee is the translated function, hence the denotation of the term of
    -- the callee, by its `deep_eq`.
    (hcal : ∀ (i : Nat) (hi : i < insts.length),
      (∀ (j : Nat) (hj : j < i),
        CalleeOKR W₀ insts[j].R insts[j].C prog insts[j].name (summ insts[j].name) insts[j].model) →
      insts[i].callees W₀ prog summ) :
    -- then every instance computes its model (`Inst.model`: the denotation of its term)
    ∀ (i : Nat) (hi : i < insts.length),
      CalleeOKR W₀ insts[i].R insts[i].C prog insts[i].name (summ insts[i].name) insts[i].model

-- `crate_correct_rec` (`CompileLRec.lean`) is the same for definitions of any type (the globals,
-- the functions which are not in `Result`: the contract `CalleeOKV`, on the value of the model)
-- and with recursion: an instance which calls itself, or a group of mutually recursive ones, by
-- fixpoint induction on the model.
```

**Instantiated.**

```lean
-- `#deep_l_theorem crate` (`LDriver.lean`) defines, in the namespace of the crate:
--   lDefs   its closed definitions which compile to L, are not recursive and pass the check,
--           callees first (`SDef`: the term of a function or a global, with what it is)
--   lSumm   their summaries
--   lProg   their program: the function `compile` then `compileFn` give for each, and the
--           division and allocation routines (the program `#deep_l` prints)
-- and proves `crate_correct_rec` on them, through `crate_correct_checked` (`CompileLCheck.lean`;
-- the names of the compiler are shortened here):
theorem l_correct
    -- no hypothesis but the platform (and those of the denotation theorems, `lHyps`, if any):
    -- one check of all the definitions (their IR, their call sites, their compilation to L,
    -- their names) is evaluated by `native_decide`; each definition has its model from its
    -- denotation theorem (`lDef.«name»_ok`)
    (hplat : System.Platform.numBits = 64) :
    ∀ i (hi : i < lDefs.length),
      CalleeOKV WEnv.closed lDefs[i].R lDefs[i].C lProg lDefs[i].name (lSumm lDefs[i].name)
        (fun xs => lDefs[i].e.denote xs)

-- Unfolding the contract on one function leaves no hypothesis on the compilers: they are in
-- the definition of `lProg` (`tests/lean/Modinv/EndToEnd.lean`; `inv_mod` is the translated
-- Rust function, which computes on arrays of limbs):
theorem inv_mod_l (hplat : System.Platform.numBits = 64) (a v : U64)
    -- when the model returns `v` on `a`,
    (hv : inv_mod a = .ok v) :
    -- in any well-formed arena with `Nb` free words (the arrays live there: 256 words),
    ∃ Nb, ∀ mem : L.Mem, ArenaOK mem → Nb ≤ free mem →
      -- some fuel runs the L function `inv_mod` (`lDefs[22].name`) on the word of `a` to the
      -- word of `v`,
      ∃ n mem', L.run lProg n lDefs[22].name [UInt64.ofBitVec a.bv] mem = .ok ([UInt64.ofBitVec v.bv], mem') ∧
        -- nothing below the old `TOP` of the arena written
        MemExt mem mem'

-- And on arrays. `Limbs mem off a`: the limbs of `a` are the four words of the arena at the
-- offset `off`, below `TOP`, which is what the representation of a `[u64; 4]` unfolds to.
theorem mul_limbs_l (hplat : System.Platform.numBits = 64) (a b r : Array U64 4#usize)
    -- when the model returns `r` on `a` and `b`,
    (hv : mul_limbs a b = .ok r) :
    -- on the offsets `pa` and `pb` of two blocks of the arena holding their limbs,
    ∃ Nb, ∀ (mem : L.Mem) (pa pb : Nat), ArenaOK mem → Limbs mem pa a → Limbs mem pb b → Nb ≤ free mem →
      -- the L function `mul_limbs` (`lDefs[14].name`) returns an offset `pr`:
      ∃ n mem' pr, L.run lProg n lDefs[14].name [UInt64.ofNat pa, UInt64.ofNat pb] mem =
          .ok ([UInt64.ofNat pr], mem') ∧
        -- nothing below the old `TOP` is written (the blocks of `a` and `b` are as they were),
        -- and the block at `pr`, a new one, holds the limbs of `r`
        MemExt mem mem' ∧ Limbs mem' pr r
```

These theorems depend on the axioms of `fn_correctU`; `l_correct` adds the two
`native_decide`. On curve25519-dalek the compiler covers 1,601 of the 1,696 functions; the
theorem is instantiated on the test crate (`Tests/LCrate.lean`; `Tests/LRec.lean` for its
recursive functions, whose groups are stated by hand) and on modinv, not on dalek yet. That
the program `#deep_l` prints is `lProg` is a check (`#guard`, in the modinv example), not a
theorem.

## What is covered

- **Language.** Scalars and their checked and wrapping operations, booleans, chars, tuples,
  ADTs (the "representable" ones: finitely many variants of the crate's types), `if`,
  `match`, `let`, loops (`ControlFlow`), calls and globals at closed instances, the slice
  and array primitives (with the sub-slices `&s[i..j]` and `&s[..]`, the mutable sub-slices
  `&mut a[i..j]` of an array, and `copy_from_slice`), `div_ceil` and the conversions of the
  scalars to and from bytes, the matches on the value of a `usize`,
  iterators over ranges and slices, the borrow idioms of Aeneas
  (backward functions of `index_mut` and friends, lowered to in-place updates, M.0).
  The `IndexMut` of a type wrapping an array (the primitive, wrapped) is inlined in its
  callers (`#deep_inline`, `Inline.lean`: a variant of each caller's term with its theorem).
  The functions with trait clauses called at closed instances are instantiated by the
  printer (their bodies at the instances, with their theorems). A function whose term uses
  what the IR does not have can be given a replacement written by hand and proved equal
  (`#deep_replace`, `Replace.lean`; the `IterMut` update loop unrolled; on dalek, the
  conversions of `read_le_u64_into` and the precomputed tables as data). Not covered: closures (lambdas, applications of variables outside the idioms),
  recursion (loops only), traits at open instances.
- **IR and C.** The deep test crate (`Aeneas/Deep/Tests`): 40/43 terms compile (the 3
  refusals are closures). curve25519-dalek (`build/dalek-trial/`, a clone of the main
  repository https://github.com/dalek-cryptography/curve25519-dalek, whose Lean project is
  `curve25519-dalek/lean`, at `0040d7b0`; the configuration `64bit-tables`): 1,672/2,013
  terms compile, 1,590/1,700 functions (23 of them models: 20 of `subtle`, 2 of
  `core::array::from_fn` at the closures of the field arithmetic, `zeroize` on `bool`; 13 the
  dispatchers on the target at that configuration; 64 the instances of the functions with
  trait clauses, the `select` of the lookup tables and their `Default` at the points; 10
  replacements: `square2` of both backends, `read_le_u64_into` and its loop, the six tables of
  the base point) print to clang-clean C (32,089 lines) under the proved ownership discipline,
  which refuses 26 instances (22 for aliased arguments, 4 for a use after a store).
  The 28 which use a structure holding a vector print since phase M.5 (the memory semantics
  holds a structure with its fields). Vectors of vectors and slices of slices are rendered
  since phase M.5b, and the instances of the generic functions at a type which holds views
  since phase M.5c (dalek has none of either). The unproved check of phase M.0 let 1,391
  through.
- **The measure: the closure of an output** (`Blockers.lean`, `Closure.lean`, `#deep_report`,
  `#deep_closure`; not verified, an analysis). The counts above say little of what an output
  is good for: an instance is usable when every instance it calls, transitively, is in the
  output (it is *closed*). `#deep_report` lists every node of a term the compiler does not
  compile, not the first (`Compile.blockers`, compared with the compiler on every term by
  `#deep_report check`); `#deep_c` and `#deep_l` write the graph of their output
  (`closure := "file"`: every instance, the causes of its refusal, the instances its deep
  term refers to), and `#deep_closure` measures it from a set of roots, by cause or by
  groups of causes. On dalek: 1,528 of the 1,710 instances of the C are closed (89%), 607
  of 679 for the configuration `64bit-tables`, and all 241 which 19 entry points of that
  configuration reach: the 19 entry points are closed in C (X25519, the arithmetic of the
  scalars, `decompress` and `compress` of the Edwards points, their addition, their
  multiplication by a scalar and by the base point, the verification of Ed25519
  (`vartime_double_scalar_mul_basepoint`), Ristretto's `decompress`, `compress`,
  `from_uniform_bytes` and multiplication by a scalar). In L, 1,551 of 1,710, 613 of 679 and
  all 241: the 19 entry points are closed in L too (`PLAN-compiler.md`, "Dalek coverage").
- **Crates translated for several targets** (`Target.lean`, `#deep_targets`). A function whose
  body differs between the configurations is a dispatcher on the opaque `target`
  (`let tgt ← get_target; if tgt = "64bit-tables" then f.«64bit-tables» x else …`), whose deep
  term does not compile. `#deep_targets crate [configurations]` gives each dispatcher, at each
  configuration `t`, the deep term of the call of its branch (`f.deep_target.«t»`) with its
  denotation theorem under `target = t` (`f.deep_target_eq.«t»`, by `simp` and the kernel), and
  the drivers take the configuration (`target := "t"`). The crate theorem is stated at a
  configuration (`#deep_l_theorem … target := "t"`), under the hypothesis `target = t`.
- **External code, from its Lean models** (`Model.lean`). An external type whose Lean model
  is a definition of a scalar type has the descriptor of that type (`subtle::Choice` is a
  `u8`); one whose Lean model is a structure or an enumeration with fields of parameter,
  scalar or boolean types is described like a type of the crate (`subtle::CtOption<T>`: its
  variants, eliminator, constructor and projectors, so it has a layout); a call to a function
  with trait clauses at trait instances is unfolded to the calls its Lean definition makes
  when it is made of calls only (`Into::into`, `subtle`'s `conditional_negate` and
  `conditional_swap`, dalek's `is_identity`: 70 leaves of dalek), and, when the function has
  no body, is the call of a function of the closed world for this instance
  (`f__types__instances`: `ct_eq` on `[u8]`, `conditional_select` on `[u8; 32]`); so is a
  builtin which takes a closure, at a closed closure (`core::array::from_fn`, whose model is
  proved equal to Aeneas's definition). The
  opaque external functions get a body from a model given next to the crate: for dalek,
  `build/dalek-trial/SubtleModels.lean` models the 20 operations of `subtle` the crate calls
  (the scalar operations, the two instances above, with a loop each, and `CtOption::new`;
  branch-free in the secrets, each proved to meet the repository's contract, under the
  assumption that the opaque function is its model).
- **L.** Scalars, tuples, ADTs, control flow, calls, division via two routines (`__udiv64`,
  `__urem64`, binary long division, proved: `DivIn.divOK`; the signed divisions on the
  magnitudes), arrays,
  slices and vectors in the arena (index, update, push, length, repeat, literals,
  `to_slice`/`from_slice`, the borrows of `index_mut`), the `usize` range iterators (with
  `rev` and `step_by`) and the slice iterators, 128-bit scalars as two words (generic
  `n`-limb arithmetic), recursive functions, alone or in mutually recursive groups (in the
  theorem by fixpoint induction: `Tests/LRec.lean` proves `i32_id`, and `is_even`/`is_odd`,
  end to end). Not yet: 128-bit division and shifts by a variable amount. The modinv example (multi-limb arithmetic on arrays) compiles 24/24 functions
  and the vendored interpreter agrees with the Lean model (`Modinv/GenL.lean`,
  `build/examples/modinv.l`). **The crate theorem, instantiated** (phase L.6):
  `#deep_l_theorem crate` (`LDriver.lean`) states and proves, for the closed definitions of a
  crate compiled to L and not recursive, callees first, that they are correct in their program
  (`l_correct`), from one Boolean check of all the definitions (their IR, their call sites, their
  compilation to L, their names: `checkAll`, evaluated by the compiled code on computable copies
  of the tables of the crate, proved equal to them) and one theorem per definition (its model,
  from its denotation theorem: `crate_correct_checked`, `CompileLCheck.lean`); the hypotheses
  are those of the denotation theorems (the configuration, the assumptions of models). The
  program of the theorem, `lProg`, computes (on copies of the tables of the crate, proved equal
  to them) and is written as con-agua's text (`output := "file"`): the file the theorem is about
  is the one con-agua compiles, and the driver checks it is, function by function, the program
  `#deep_l` prints. Dalek: 1,551 definitions at `64bit-tables` (all those the measure finds
  closed in L, the 19 entry points among them), under `target = "64bit-tables"` and
  `subtle.Models`, in about 5 minutes (`build/dalek-trial/TheoremDalek.lean`,
  `l/dalek-lprog.l`). `Modinv/EndToEnd.lean` does it for the
  24 definitions of modinv (`inv_mod_l`: the L function `inv_mod` returns the word of the
  result; `mul_limbs_l`: the L function `mul_limbs`, on the offsets of two blocks of limbs,
  returns the offset of a new block holding the limbs of the product); `Modinv/L/run.sh` runs the samples on con-agua's interpreter and compiles them to
  x86-64 with con-agua's `e2e-l asm`, the executables (`harness.c`) running on an x86-64 Linux
  runner.
  Dalek: 1,615/1,700 functions (the instances of the crate at `64bit-tables`, the 13
  dispatchers among them, 23 models: `subtle`, `from_fn`, `zeroize` on `bool`, 64
  instances of functions with trait clauses, and the 10 replacements: `square2`,
  `read_le_u64_into`, the tables), including the field and scalar
  multiplications of the 64-bit backend, the constant-time selections and comparisons, the
  Montgomery ladder and the lookup tables of the multiplications of points; of the others, 69 do not compile to
  the IR, 1 converts a `u128` to bytes, 9 use types with no layout (`RangeInclusive`, `core::result::Result`, `IterMut`),
  6 take closures. (Dalek's crate tables are noncomputable: the
  driver reads their signatures off by reduction.)
  The stores in place are done and proved (phases L.5c, L.5d G3 to G6):
  `Array.update` on an array (of any element) the function owns (a fresh array, a copy, the
  result of a store, a value moved out of variables, through tuple patterns, or owned by
  every branch) and does not read after, and the setter of a borrow of an owned array of
  elements without blocks (`let (x, back) ← index_mut a i; let a' := back v`). Across calls
  (phase L.5d G4), each instance has a summary, inferred callees first: the array
  parameters it consumes (stores into in place; its callers transfer a dead owned array and
  copy the others) and the positions of its result it owns. The state of a loop owns the
  blocks moved into it across the iterations (G5), each iteration passing them to the body.
  A summary may consume arrays of any element (G6: the block of the array owned, those of the
  elements shared); reading an element keeps the array owned, and `[x; n]` owns its block
  whatever `x`. On dalek, 289 of the 331 stores in place, 45 copies (3 at calls; no loop state
  copied per iteration), 485 allocations down to 199; most of the other copies are the
  `vecPush`es of the batch functions.

## What the C looks like

Snippets of the generated C (`build/examples/modinv.c` from `tests/src/modinv.rs`, and the
C of the deep test crate `Aeneas/Deep/Tests/Shallow.lean`, whose Lean models are written
as Aeneas translates the Rust; the Rust of those is reconstructed). Values are passed
and returned by value; every IR temporary is a C local; the C is the unchecked semantics.
The snippets are lightly condensed (`...`, locals inlined into a call) for the page.

**Checked arithmetic becomes wrapping arithmetic.** The overflow check of the model is a
failure, which `compile_execU` lets the C skip; the casts force the unsigned, wrapping C
operation at the width of the type. An array is a struct holding a C array, read in place.

```rust
let p = a[i] * b[j];     // in `mul_limbs(a: &[u64; 4], b: &[u64; 4])`
```
```c
struct arr_u64_4 { uint64_t data[4]; };

  uint64_t x7 = p0.data[p2];
  uint64_t x9 = p1.data[x5];
  uint64_t t10 = ((uint64_t)((uint64_t)x7 * (uint64_t)x9));
```

**Structs and enums are flat C structs**, an enum a tag and a union of its variants;
`match` is a `switch` on the tag.

```rust
fn opt_or(o: Option<u32>, d: u32) -> u32 { match o { None => d, Some(x) => x } }
```
```c
struct option__u32 { uint32_t tag; union { struct { unit_t _dummy; } v0; struct { uint32_t f0; } v1; } u; };

uint32_t opt_or(option__u32 p0, uint32_t p1) {
  option__u32 s0 = p0;
  switch (s0.tag) {
  case 0: { return p1; break; }
  case 1: { uint32_t x1 = s0.u.v1.f0; return x1; break; }
  default: abort();
  }
}
```

**A `while` loop is a loop function.** Aeneas translates the loop to a function on its
state; the body returns a `ControlFlow` (tag, then the next state or the result) and the
IR runs it in a `for (;;)` over a struct of the state. The arrays of the state are in the
struct, by value.

```rust
while exp > 0 { if exp & 1 == 1 { result = mul_limbs(&result, &b); } b = mul_limbs(&b, &b); exp >>= 1; }
```
```c
struct tup3_u64_arr_u64_4_arr_u64_4 { uint64_t f0; arr_u64_4 f1; arr_u64_4 f2; };
struct cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4 { uint32_t tag; union { tup3_u64_arr_u64_4_arr_u64_4 cont; arr_u64_4 done; } u; };

cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4 pow_limbs_loop_body(uint64_t p0, arr_u64_4 p1, arr_u64_4 p2) {
  if ((p0 > UINT64_C(0))) {
    ...
    arr_u64_4 t2;
    if ((x1 == UINT64_C(1))) { t2 = mul_limbs(p1, p2); } else { t2 = p1; }
    arr_u64_4 x3 = t2;
    arr_u64_4 x5 = mul_limbs(p2, p2);
    uint64_t x7 = (p0 >> ((int32_t)1));
    return ((cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4){ .tag = 0, .u.cont = ((tup3_u64_arr_u64_4_arr_u64_4){ x7, x3, x5 }) });
  } else {
    return ((cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4){ .tag = 1, .u.done = p1 });
  }
}

arr_u64_4 pow_limbs_loop(uint64_t p0, arr_u64_4 p1, arr_u64_4 p2) {
  tup3_u64_arr_u64_4_arr_u64_4 st0 = ((tup3_u64_arr_u64_4_arr_u64_4){ p0, p1, p2 });
  for (;;) {
    cf_tup3_u64_arr_u64_4_arr_u64_4_arr_u64_4 cf4 = pow_limbs_loop_body(st0.f0, st0.f1, st0.f2);
    if (cf4.tag == 0) { st0 = cf4.u.cont; } else { return cf4.u.done; }
  }
}
```

**A mutable borrow becomes an in-place store.** Aeneas translates `a[i] += 1` to a call of
`index_mut` returning the element and a *backward function*, applied to the new value to
rebuild the array. The compiler recognises the idiom (phase C) and prints the store; the
ownership discipline (phase M) guarantees the buffer it stores into is not read again elsewhere.
Arrays are structs holding a C array (so the copy `r6 = c0` is a copy of the data; the
printer keeps it, a C compiler elides it), slices a pointer and a length, vectors a pointer,
a length and a capacity.

```rust
fn arr_incr(a: [u32; 4], i: usize) -> [u32; 4] { let mut a = a; a[i] += 1; a }
```
```lean
def arr_incr (a : Array U32 4#usize) (i : Usize) : Result (Array U32 4#usize) := do
  let (x, index_mut_back) ← Array.index_mut_usize a i
  let x1 ← x + 1#u32
  ok (index_mut_back x1)
```
```c
struct arr_u32_4 { uint32_t data[4]; };

arr_u32_4 arr_incr(arr_u32_4 p0, size_t p1) {
  arr_u32_4 c0 = p0;
  size_t i1 = p1;
  uint32_t x2 = c0.data[i1];
  uint32_t x3 = x2;
  uint32_t t4 = ((uint32_t)((uint32_t)x3 + (uint32_t)((uint32_t)1)));
  uint32_t x5 = t4;
  arr_u32_4 r6 = c0;
  r6.data[i1] = x5;
  return r6;
}
```

## What the L looks like: the arrays

The L program of the same example (`build/examples/modinv.l`: a function per line, indented
and commented here). L has words, locals and word arrays. The containers of the Rust live in
one of the arrays, `HEAP`, below a global `TOP`: an array value is *one word, the offset of
its block*, where the C has a struct holding the elements.

**An array literal is a new block.** `let mut r = [0u64; 4]` in `to_limbs`:

```
fn to_limbs 1 4                                                       # 1 parameter (v 0), 4 locals
  (seq (call (1) __alloc ((c 4)))                                     # v1 := the offset of 4 new words (TOP moves up)
  (seq (s64 0 (b add (b add (v 1) (b mul (c 0) (c 1))) (c 0)) (c 0))  # HEAP[v1 + 0] := 0
  ...                                                                 # and three more stores
  (seq (set 2 (v 1))
  (seq (call (3) to_limbs_loop ((c 0) (c 4) (v 2) (v 0)))             # the loop over 0..4 takes the block
       (ret (v 3)))))                                                 # the result: an offset
```

**A store into an array the function owns is in place.** `t[i] = x & 0xff` in the body of the
loop of `carry_pass(mut t: [u64; 4])` (`v 2` is the offset of `t`, `v 13` the index, `v 3` the
carry):

```
(set 15 (l64 0 (b add (b add (v 2) (b mul (v 13) (c 1))) (c 0))))     # HEAP[t + i]
(set 14 (v 15))
(set 16 (b add (v 14) (v 3)))                                         # x = t[i] + c
(set 17 (b and (v 16) (c 255)))
(s64 0 (b add (b add (v 2) (b mul (v 13) (c 1))) (c 0)) (v 17))       # HEAP[t + i] := x & 0xff
(set 18 (v 2))                                                        # the updated array: the same block
(set 19 (b shr (v 16) (c 8)))                                         # c = x >> 8
```

Whether a function owns an array is in its *summary* (phase L.5), which the compiler infers,
callees first, and lists at the end of the file. A function which is given an array by value
and updates it consumes it; its caller hands over a block it no longer reads, or a copy. A
function which borrows its arguments (`mul_limbs(a: &[u64; 4], b: &[u64; 4])`) consumes
nothing, and its result is a new block.

```
# carry_pass: consumes its parameters [0]
# carry_pass_loop_body: consumes its parameters [1]
# mul_limbs_loop0_loop0_body: consumes its parameters [4]
# with loop states (L.5e): 5/5 stores in place in 4 functions (arrayUpdate 5/5; in loops 5/5); copies: none; at calls: 13 transfers, 0 copies; 12 parameters consumed
```

**The runs**, by the vendored interpreter of L inside Lean (`tests/lean/Modinv/EndToEnd.lean`;
`runL f args init` gives the results and the arena up to `TOP`, from an arena holding `init`).
Nothing is freed: an inversion writes 64 blocks, the 256 words which are the `Nb` of
`inv_mod_l`.

```lean
#guard runL "to_limbs" [0x01020304] [] == some ([0], [4, 3, 2, 1])               -- a new block, at 0
#guard runL "carry_pass" [0] [300, 255, 2, 3] == some ([0, 0], [44, 0, 3, 3])    -- in place: the block at 0
#guard runL "mul_limbs" [0, 4] [3, 0, 0, 0, 0x54, 0x55, 0x55, 0x55] ==           -- a new block, at 8
  some ([8], [3, 0, 0, 0, 0x54, 0x55, 0x55, 0x55, 252, 255, 255, 255])
#guard (runL "inv_mod" [3] [] 256).map (fun r => (r.1, r.2.length)) == some ([1431655764], 256)
#guard (runL "inv_mod" [3] [] 255).isNone                                         -- a word short: the allocation aborts
```

The theorem of a function on arrays is `mul_limbs_l` above: offsets in, an offset out, the
blocks of the arguments untouched.
