import Aeneas.Deep.LDriver
import Modinv.Modinv

/-! # From Rust to L, end to end: a modular inversion on arrays of limbs

One crate through the whole pipeline of the verified compiler to L, in one file: each step
with what it takes, what it gives, and the theorem which relates the two. The outputs shown
(`#guard_msgs`, `#guard`) are checked when the file is built.

```
  Rust ──aeneas -deep──▶ Lean model ═deep_eq═ deep term ──compile──▶ IR ──compileFn──▶ L ──con-agua──▶ x64
            §1                          §2                 §3              §4, §5, §6, §7        §8
```

**The Rust** (`tests/src/modinv.rs`). The inverse of a residue modulo the prime `P = 2^32 - 5`
by Fermat's little theorem, `a⁻¹ = a^(P-2) mod P`, on residues held as four limbs in radix
`2^8`, each in a `u64` (the layout of the limbs of Poly1305 or of Curve25519, at a size where
every intermediate value fits in a word):

```rust
pub const P: u64 = 4294967291;

pub fn to_limbs(a: u64) -> [u64; 4] {
    let mut r = [0u64; 4];
    let mut x = a;
    for i in 0..4 { r[i] = x & 0xff; x >>= 8; }
    r
}

/// One pass of carries: the limbs below 2^8, and the carry out of the last one
pub fn carry_pass(mut t: [u64; 4]) -> ([u64; 4], u64) {
    let mut c = 0u64;
    for i in 0..4 { let x = t[i] + c; t[i] = x & 0xff; c = x >> 8; }
    (t, c)
}

/// The columns of the schoolbook product, those of weight 2^32 and above folded down
/// (2^32 = 5 mod P), then the carries
pub fn mul_limbs(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] { ... }

pub fn pow_limbs(base: &[u64; 4], mut exp: u64) -> [u64; 4] { ... }   // square-and-multiply

pub fn pow_mod(base: u64, exp: u64) -> u64 { of_limbs(&pow_limbs(&to_limbs(base % P), exp)) % P }

pub fn inv_mod(a: u64) -> u64 { pow_mod(a, P - 2) }
```

`inv_mod` is followed through every step; the functions on limbs show the arrays (§7). -/

open Aeneas Aeneas.Std Aeneas.Deep Aeneas.Deep.IR Aeneas.Deep.Compile Aeneas.Deep.CompileL
open Aeneas.Deep.CompileLCorrect
open CPrint (ctorName AnyDeep)

local notation "U64T" => Ty.scalar (ScalarTy.u UScalarTy.U64)
local notation "UsizeT" => Ty.scalar (ScalarTy.u UScalarTy.Usize)
/-- `[u64; 4]` -/
local notation "LimbsT" => Ty.array (Ty.scalar (ScalarTy.u UScalarTy.U64)) (CArg.lit 4 (by decide))
/-- `Range<usize>` -/
local notation "RangeT" =>
  Ty.adt (TypeRef.builtin BuiltinTy.range) [Ty.scalar (ScalarTy.u UScalarTy.Usize)] []

namespace modinv

/-! ## 1. The model: the Rust, as a Lean function

`aeneas -backend lean -deep` translates the crate to `Modinv/Modinv.lean`. The translated
functions are the *model*: pure functions in the `Result` monad, in which an overflow or an
index out of bounds is a failure. An array is a value; the loops are functions on their state.
This is what one proves things about. -/

/-- info: modinv.inv_mod (a : U64) : Result U64 -/
#guard_msgs in
#check inv_mod

/-- info: modinv.mul_limbs (a b : Std.Array U64 4#usize) : Result (Std.Array U64 4#usize) -/
#guard_msgs in
#check mul_limbs

/-- The value of the model on words, when it returns -/
def value? (r : Result U64) : Option Nat := (Option.ofResult r).map (·.val)

/-- The limbs the model returns, when it does -/
def limbs? (r : Result (Array U64 4#usize)) : Option (List Nat) :=
  (Option.ofResult r).map fun a => a.val.map (·.val)

-- `3⁻¹ = 1431655764` modulo `P`
#guard value? (inv_mod 3#u64) == some 1431655764
#guard value? (mul_mod 3#u64 1431655764#u64) == some 1
-- on limbs: `0x01020304`, least significant first
#guard limbs? (to_limbs 0x01020304#u64) == some [4, 3, 2, 1]

/-! ## 2. The deep term: the model, as data

A Lean function cannot be inspected by a Lean function. So the translation also gives, for
each function, a *deep term*: a first-order syntax tree over the closed world of the crate
(tables of its types, functions and globals), with variables as de Bruijn indices. Here is the
one of `inv_mod`: `let x ← P - 2; pow_mod a x`. -/

example : inv_mod.deep =
    .bind
      (.scalarBinop .sub (.u .U64) (.global GlobalName.P [] [] U64T rfl) (.uscalarLit .U64 2 (by decide)))
      .var
      (.call (.crate FunName.pow_mod) [] [] [U64T, U64T] (.result U64T) rfl rfl
        (.cons (.var (.succ .zero)) (.cons (.var .zero) .nil))) := rfl

/-! The deep term *denotes* a function (`Expr.denote`, an interpreter into the `Result` monad),
and that function is the model: the theorem is generated with the term, and proved by
reflexivity. From here on the compilers work on the deep terms, and their theorems are about
`denote`. -/

example (a : U64) : inv_mod a = inv_mod.deep.denote (a ::ₑ .nil) := inv_mod.deep_eq a
example (a b : Array U64 4#usize) : mul_limbs a b = mul_limbs.deep.denote (a ::ₑ b ::ₑ .nil) :=
  mul_limbs.deep_eq a b

/-! ## 3. The first compiler: from the deep term to the IR

`Compile.compile` turns a deep term into a statement of the *IR* (`Aeneas/Deep/IR.lean`): a
C-shaped language (statements, A-normal form, loops with a state, calls) on the same values.
It fails on what it does not cover (a closure which is not the backward function of a borrow,
for one). -/

example : (compile inv_mod.deep).toBool = true := by decide
example : (compile carry_pass_loop.body.deep).toBool = true := by decide
example : (compile mul_limbs.deep).toBool = true := by decide

/-! **The IR of `inv_mod`**, the term itself: `compile` computes it, so the equation holds by
reflexivity. The IR has two layers. The *statements* (`Stmt`) are what may fail or branch:
here a checked subtraction, which `bindStmt` binds to a variable (the pattern `.var`), and a
call in tail position, whose value is the value of the function (a call gives the value: its
type is `U64T`, where the deep term said `.result U64T`). The *expressions* (`IExpr`) are
pure and total: the global `P`, a literal, the variables (de Bruijn indices: `.zero` is the
difference just bound, `.succ .zero` the parameter `a`). -/

example : compile inv_mod.deep = .ok
    (.bindStmt
      (.scalarBinop .sub (.u .U64) (.global GlobalName.P [] [] U64T rfl) (.uscalarLit .U64 2 (by decide)))
      .var
      (.call (.crate FunName.pow_mod) [] [] [U64T, U64T] U64T rfl rfl
        (.cons (.var (.succ .zero)) (.cons (.var .zero) .nil)))) := rfl

/-! The IR has no concrete syntax of its own. The C printer renders it statement by statement,
so the two read side by side: the parameter is `p0`; the bound statement is a temporary
(`t0`) and the variable of the pattern (`x1`); the call in tail position is the `return`. The
checks of the model are not rendered (the subtraction wraps): this is the unchecked semantics
of the IR, below. -/

/-- The C the printer writes for a deep term: `compile`, then the rendering of the IR (the
printer runs its checks on the body with nothing known of the callees) -/
def showC {Γ : List (Ty TypeName)} {τ : Ty TypeName} (f : String)
    (e : Expr TypeName FunName GlobalName ⟨[], []⟩ Γ τ) : IO Unit :=
  IO.println (CPrint.printFunction (N := TypeName) (F := FunName) (G := GlobalName)
    (fun _ _ => Mem.Summary.any) [] [] [] f e).text

/--
info: uint64_t inv_mod(uint64_t p0) {
  uint64_t t0 = ((uint64_t)((uint64_t)P() - (uint64_t)UINT64_C(2)));
  uint64_t x1 = t0;
  return pow_mod(p0, x1);
}
-/
#guard_msgs in
#eval showC "inv_mod" inv_mod.deep

/-! Where the deep term is already a sequence of bindings, as here, the IR is close to it. The
two differ where the deep term uses a function as a value. A loop is `loop` applied to a
closure in the deep term (`.loop (.lam state pattern body) init`); in the IR it is a
statement: the pattern of its state, the initial state, and the body, which returns
`continue` with the next state or `break` with the result (a `ControlFlow`). The loop of
`carry_pass`, on a range, the limbs and the carry, whose body is a function of the crate: -/

example : compile carry_pass_loop.deep = .ok
    (.loop
      -- the state: a triple, matched by a pattern of three variables
      (.tuple (.cons .var (.cons .var (.cons .var .nil))))
      -- the initial state: the three parameters
      (.tuple (.cons (.var .zero) (.cons (.var (.succ .zero))
        (.cons (.var (.succ (.succ .zero))) .nil))))
      -- the body, on the three variables of the pattern
      (.call (.crate FunName.carry_pass_loop_body) [] [] [RangeT, LimbsT, U64T]
        (.controlFlow (.tuple [RangeT, LimbsT, U64T]) (.tuple [LimbsT, U64T])) rfl rfl
        (.cons (.var .zero) (.cons (.var (.succ .zero))
          (.cons (.var (.succ (.succ .zero))) .nil))))) := rfl

/-! As C: the state is a variable (`st0`, a struct of its three components), assigned the
initial state; the loop is `for (;;)`; the pattern declares its variables from the state
(`x1`, `x2`, `x3`); the body gives a `ControlFlow` (`cf4`, a tag and a union): `continue`
assigns the next state, `break` returns the result, the loop being in tail position. The
types are structs: a range, a tuple, and an array, which is a struct holding a C array, so
that it is passed and assigned by value. -/

/--
info: tup2_arr_u64_4_u64 carry_pass_loop(range__usize p0, arr_u64_4 p1, uint64_t p2) {
  tup3_range__usize_arr_u64_4_u64 st0 = ((tup3_range__usize_arr_u64_4_u64){ p0, p1, p2 });
  for (;;) {
    range__usize x1 = st0.f0;
    arr_u64_4 x2 = st0.f1;
    uint64_t x3 = st0.f2;
    cf_tup3_range__usize_arr_u64_4_u64_tup2_arr_u64_4_u64 cf4;
    cf4 = carry_pass_loop_body(x1, x2, x3);
    if (cf4.tag == 0) { st0 = cf4.u.cont; } else {
      return cf4.u.done;
      break;
    }
  }
}
-/
#guard_msgs in
#eval showC "carry_pass_loop" carry_pass_loop.deep

/-! **The theorem of the first compiler.** The IR has two semantics. The *checked* one,
`Stmt.exec`, is the model's: it fails where the model fails, and `compile_correct` is an
equation. With `deep_eq`, the IR computes the translated function: -/

theorem inv_mod_ir {s} (h : compile inv_mod.deep = .ok s) (a : U64) :
    s.exec (a ::ₑ .nil) = inv_mod a := by
  rw [compile_correct inv_mod.deep s h, inv_mod.deep_eq]

/-! The *unchecked* one, `Stmt.execU`, is what the generated code computes: wrapping
arithmetic, no check, `none` where the behaviour is undefined. On a run where the model
returns a value, it returns the same (`compile_execU`): nothing is said of the others. -/

theorem inv_mod_irU {s} (h : compile inv_mod.deep = .ok s) (a v : U64) (hv : inv_mod a = .ok v) :
    s.execU (a ::ₑ .nil) = some v :=
  compile_execU inv_mod.deep s h _ v (by rw [← inv_mod.deep_eq]; exact hv)

end modinv

/-! ## 4. The second compiler: from the IR to L

L is the language of [con-agua](https://github.com/leanprover/con-agua), a verified compiler to
x64: words, numbered locals, word arrays, functions returning several words. `compileFn` turns
the IR of a function into an L function. It needs the *summaries* of the functions of the
crate (which arrays each stores into in place, §7), which the driver infers, callees first.

`#deep_l_theorem crate` does it for a whole crate and proves the result correct. It defines, in
the namespace of the crate: `lDefs`, its definitions, callees first; `lSumm`, their summaries;
`lProg`, their L program (each function is `compile` then `compileFn` of its deep term), with
the three routines the compiler emits (two divisions and the allocator); and the theorem
`l_correct` (§6). The three definitions with order comparisons bring the proof of their
instances (the others need none). -/

/--
info: #deep_l_theorem: 24 definitions, callees first: P, carry_pass_loop_body, carry_pass_loop, carry_pass, carry_loop_body, carry_loop, carry, to_limbs_loop_body, to_limbs_loop, to_limbs, mul_limbs_loop0_loop0_body, mul_limbs_loop0_loop0, mul_limbs_loop0_body, mul_limbs_loop0, mul_limbs, pow_limbs_loop_body, pow_limbs_loop, pow_limbs, of_limbs_loop_body, of_limbs_loop, of_limbs, pow_mod, inv_mod, mul_mod
the program: 27 functions, each the function of the printed program at its name (0 of the printed program are not in the theorem)
with the proof of their comparisons: carry_loop_body, mul_limbs_loop0_loop0_body, pow_limbs_loop_body
-/
#guard_msgs in
#deep_l_theorem modinv

namespace modinv

-- the 24 definitions, and the routines `__udiv64`, `__urem64`, `__alloc`
#guard lProg.length == 27

/-! To read the L of a function: its statements one per line, in the syntax `#deep_l` writes
for con-agua (the sequences flattened, the branches and the loops indented). -/

/-- The text of an L statement, of an L condition -/
def serS (s : L.Stmt) : String := ((L.E2E.serS s).run #[]).1
def serC (c : L.Cond) : String := ((L.E2E.serC c).run #[]).1

/-- The statements of a body, one per line -/
partial def lines (ind : String) : L.Stmt → List String
  | .seq s t => lines ind s ++ lines ind t
  | .ite c s .skip => [s!"{ind}(if {serC c}"] ++ lines (ind ++ "  ") s ++ [s!"{ind})"]
  | .ite c s t =>
    [s!"{ind}(if {serC c}"] ++ lines (ind ++ "  ") s ++ [s!"{ind} else"] ++ lines (ind ++ "  ") t ++ [s!"{ind})"]
  | .while c s => [s!"{ind}(while {serC c}"] ++ lines (ind ++ "  ") s ++ [s!"{ind})"]
  | s => [ind ++ serS s]

/-- Print the function `f` of the program: its name, the numbers of its parameters and of its
locals, its body -/
def showL (f : String) : IO Unit :=
  match lProg.lookup f with
  | some fd => IO.println (s!"fn {f} {fd.nparams} {fd.nlocals}\n" ++ "\n".intercalate (lines "  " fd.body))
  | none => IO.println s!"no function {f}"

/-! The L function `inv_mod`: one parameter (the local `v 0`), four locals. A call names the
locals which get its results; `P` is a function with no parameter. -/

/--
info: fn inv_mod 1 4
  (call (2) P ())
  (set 1 (b sub (v 2) (c 2)))
  (call (3) pow_mod ((v 0) (v 1)))
  (ret (v 3))
-/
#guard_msgs in
#eval showL "inv_mod"

/-! It is the second compiler on the output of the first: -/

/-- The L function of a deep term: `compile` to the IR, `compileFn` to L -/
def toL {Γ : List (Ty TypeName)} {τ : Ty TypeName} (f : String)
    (e : Expr TypeName FunName GlobalName ⟨[], []⟩ Γ τ) : Option L.FunDecl :=
  match compile e with
  | .ok s => (compileFn lSumm f (subst [] []) (substCArg []) s).toOption.map (·.1)
  | .error _ => none

#guard (toL "inv_mod" inv_mod.deep).map reprStr == (lProg.lookup "inv_mod").map reprStr
#guard (toL "mul_limbs" mul_limbs.deep).map reprStr == (lProg.lookup "mul_limbs").map reprStr

/-! ## 5. Running the L program

`L.run` is the semantics of L (`Aeneas/Deep/L/Semantics.lean`, a copy of con-agua's: the one
its theorem to x64 is about). It is an interpreter with fuel, so the program runs inside Lean.
The memory has a word array, `HEAP`, and a global, `TOP`: the *arena* the arrays of the Rust
live in (§7). -/

/-- A memory whose arena holds the words `init` (`TOP` past them), with `room` free words -/
def arena (init : List L.Word) (room : Nat) : L.Mem :=
  (L.Mem.ofWords [(L.TieredArray.t0 HEAP, (init ++ List.replicate room 0).toArray)]).setG TOP
    (UInt64.ofNat init.length)

/-- Run the function `f` of the program on the words `args`, in an arena holding `init`: its
results, and the arena up to `TOP` -/
def runL (f : String) (args : List L.Word) (init : List L.Word) (room : Nat := 4096) :
    Option (List L.Word × List L.Word) :=
  match L.run lProg 10000000 f args (arena init room) with
  | .ok (r, m) => some (r, (m.words (L.TieredArray.t0 HEAP)).toList.take (m.glob TOP).toNat)
  | .error _ => none

/-- The word the function `f` returns on words -/
def runW (f : String) (args : List Nat) : Option Nat :=
  (runL f (args.map UInt64.ofNat) []).bind fun r => r.1.head?.map (·.toNat)

-- the L function `inv_mod` on the word `3`
#guard runW "inv_mod" [3] == some 1431655764
#guard runW "mul_mod" [3, 1431655764] == some 1
-- the L function and the model, on some words (`P - 1`, `P`, a word above `2^32`)
#guard [0#u64, 1#u64, 2#u64, 3#u64, 123456789#u64, 4294967290#u64, 4294967291#u64, 1099511627793#u64].all
  fun a => runW "inv_mod" [a.val] == value? (inv_mod a)

/-! ## 6. The theorem: the L program computes the model

What the runs show on eight words, `l_correct` proves of every definition and every input:
each L function of `lProg` meets its contract (`CalleeOKV`) for the denotation of its deep
term. No hypothesis but the platform (`usize` is 64 bits). -/

example (hplat : System.Platform.numBits = 64) : ∀ i (hi : i < lDefs.length),
    CalleeOKV WEnv.closed lDefs[i].R lDefs[i].C lProg lDefs[i].name (lSumm lDefs[i].name)
      (fun xs => lDefs[i].e.denote xs) :=
  l_correct hplat

/-! It is the composition of the steps above, for each definition, callees first
(`crate_correct_rec`):

- `fn_correctU`, the theorem of the second compiler: the L function computes the *unchecked*
  semantics of its IR (§4);
- `compile_correct`, the theorem of the first: a value of the deep term is a value of its IR
  (§3);
- `deep_eq`: the functions the call sites of the IR name are the denotations of the terms of
  the callees (§2), which are correct by induction.

The contract speaks of layouts, of words which represent values, of the arena. On a function
on words it unfolds to a plain statement. First its general form, for a function which stores
into none of its arguments: -/

/-- The contract of a function which consumes no parameter, without the conditions on its
summary and without frame: the memory is only extended -/
theorem calleeOKR_plain {inputs : List (Ty TypeName)} {τ : Ty TypeName} {prog : L.Prog} {f : String}
    {sm : Summ} {impl : Env TypeName (WEnv.closed.instW [] []).env inputs →
      Result (τ.denote (WEnv.closed.instW [] []).env)}
    (h : CalleeOKR (N := TypeName) WEnv.closed [] [] prog f sm impl) (hsm : sm.consumed = []) :
    ∃ ls l, layoutsAt (layoutF (maxDepth - 1)) (substs [] [] inputs) = .ok ls ∧
      layoutAt (layoutF (maxDepth - 1)) (subst [] [] τ) = .ok l ∧
      ∀ xs v, Option.ofResult (impl xs) = some v → ∃ Nb, ∀ (mem : L.Mem) (ws : List L.Word), ArenaOK mem →
        RepEnvF (WEnv.closed.instW [] []) (fun _ => False) mem ls inputs xs ws → Nb ≤ free mem →
        ∃ n mem' ws', L.run prog n f ws mem = .ok (ws', mem') ∧ MemExt mem mem' ∧
          Rep (WEnv.closed.instW [] []) mem' l τ v ws' := by
  obtain ⟨ls, l, hls, hl, hrun⟩ := h
  rw [hsm, consumedPos_nil] at hrun
  refine ⟨ls, l, hls, hl, fun xs v hv => ?_⟩
  obtain ⟨Nb, hNb⟩ := hrun xs v hv
  refine ⟨Nb, fun mem ws hok hrep hfree => ?_⟩
  obtain ⟨n, mem', ws', hrun', hext, -, hrep', -⟩ :=
    hNb (fun _ => False) mem ws hok (fun _ h => h.elim) hrep (ArgsOwned_none outP_nil _ _ _) hfree
  exact ⟨n, mem', ws', hrun', hext.mono fun _ h => ownW_none outP_nil _ _ _ h, hrep'.1⟩

/-- The word of a `u64` is its bit vector -/
theorem scalarWord_u64 (x : U64) : scalarWord (.u .U64) x = UInt64.ofBitVec x.bv := by
  simp [scalarWord]

-- the definitions, callees first: `inv_mod` is the 23rd, `mul_limbs` the 15th
#guard (lDefs.map SDef.name)[22]? == some "inv_mod"
#guard (lDefs.map SDef.name)[14]? == some "mul_limbs"

/-- **End to end, on words.** Whenever the Rust function `inv_mod` (its model) returns `v` on
`a`, in any well-formed arena with enough free words, some fuel runs the L function `inv_mod`
of the program on the word of `a` to the word of `v`, the memory only extended (`MemExt`:
nothing below the old `TOP` of the arena is written). The arrays of limbs are inside: they are
what the `Nb` free words are for. -/
theorem inv_mod_l (hplat : System.Platform.numBits = 64) (a v : U64) (hv : inv_mod a = .ok v) :
    ∃ Nb, ∀ mem : L.Mem, ArenaOK mem → Nb ≤ free mem → ∃ n mem',
      L.run lProg n lDefs[22].name [UInt64.ofBitVec a.bv] mem = .ok ([UInt64.ofBitVec v.bv], mem') ∧
        MemExt mem mem' := by
  have h : CalleeOKR (inputs := [U64T]) (τ := U64T) WEnv.closed [] [] lProg lDefs[22].name
      (lSumm lDefs[22].name) (fun xs => inv_mod.deep.denote xs) := l_correct hplat 22 (by decide)
  -- `inv_mod` consumes no parameter (its summary, evaluated)
  obtain ⟨ls, l, hls, hl, hrun⟩ := calleeOKR_plain h (by native_decide)
  -- the layouts the compiler found: one word each
  cases hl
  cases hls
  obtain ⟨Nb, hNb⟩ := hrun (a ::ₑ .nil) v (by
    show Option.ofResult (inv_mod.deep.denote (a ::ₑ .nil)) = some v
    rw [ofResult_eq_some, ← inv_mod.deep_eq]; exact hv)
  refine ⟨Nb, fun mem hok hfree => ?_⟩
  obtain ⟨n, mem', ws', hrun', hext, hrep⟩ := hNb mem [UInt64.ofBitVec a.bv] hok
    ⟨[UInt64.ofBitVec a.bv], [], (RepF_scalar _ _ _ _ _ _).mpr (by rw [Rep_scalar, scalarWord_u64]), rfl, rfl⟩
    hfree
  rw [Rep_scalar, scalarWord_u64] at hrep
  subst hrep
  exact ⟨n, mem', hrun', hext⟩

/-! ## 7. The arrays

In the model and in the IR an array is a value. In L there are only words: an array is *one
word, the offset of a block* of the arena which holds its elements. The compiler allocates
(`__alloc` moves `TOP` up; nothing is freed), reads and writes the blocks, and decides which
stores can be in place.

**An array literal is a new block.** `let mut r = [0u64; 4]` in `to_limbs`. In its IR the
array is a value: the literal is a pure call (`arrayRepeat`, an expression), which `letVal`
binds, and the loop is called on the range `0..4` (a constructor), the array and the
parameter. -/

example : compile to_limbs.deep = .ok
    (.letVal
      (.call (.prim .arrayRepeat) [U64T] [.lit 4 (by decide)] [U64T] LimbsT rfl rfl
        (.cons (.uscalarLit .U64 0 (by decide)) .nil))
      .var
      (.call (.crate FunName.to_limbs_loop) [] [] [RangeT, LimbsT, U64T] LimbsT rfl rfl
        (.cons (.ctor (.builtin .range) 0 [UsizeT] [] [UsizeT, UsizeT] rfl
                 (.cons (.uscalarLit .Usize 0 (by decide)) (.cons (.uscalarLit .Usize 4 (by decide)) .nil)))
          (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))))) := rfl

/-! As C the array is a value too: a local struct (`r0`), which the literal fills, copied
into the variable of the pattern (`x1`) and given to the loop by value. -/

/--
info: arr_u64_4 to_limbs(uint64_t p0) {
  arr_u64_4 r0;
  for (size_t k = 0; k < 4; k++) r0.data[k] = UINT64_C(0);
  arr_u64_4 x1 = r0;
  return to_limbs_loop(((range__usize){ ((size_t)UINT64_C(0)), ((size_t)UINT64_C(4)) }), x1, p0);
}
-/
#guard_msgs in
#eval showC "to_limbs" to_limbs.deep

/-! In L there is no array value: four words from the allocator, their offset in the local
`v 1`, four stores (`s64 0 i e` is `HEAP[i] := e`); the range is two words, and the loop over
the limbs is given the offset of the block. -/

/--
info: fn to_limbs 1 4
  (call (1) __alloc ((c 4)))
  (s64 0 (b add (b add (v 1) (b mul (c 0) (c 1))) (c 0)) (c 0))
  (s64 0 (b add (b add (v 1) (b mul (c 1) (c 1))) (c 0)) (c 0))
  (s64 0 (b add (b add (v 1) (b mul (c 2) (c 1))) (c 0)) (c 0))
  (s64 0 (b add (b add (v 1) (b mul (c 3) (c 1))) (c 0)) (c 0))
  (set 2 (v 1))
  (call (3) to_limbs_loop ((c 0) (c 4) (v 2) (v 0)))
  (ret (v 3))
-/
#guard_msgs in
#eval showL "to_limbs"

/-! **A store into an array the function owns is in place.** The body of the loop of
`carry_pass(mut t: [u64; 4])`: `let x = t[i] + c; t[i] = x & 0xff; c = x >> 8`. In its IR the
store is a call, `arrayUpdate t i y`, whose value is the updated array: another value. In L,
the parameters are the range of the loop (`v 0`, `v 1`), the offset of `t` (`v 2`) and the
carry (`v 3`). The first lines are `Range::next` (an option: a tag and a word; the range
stepped). On `Some(i)` (the tag `v 12` is `1`, `i` is `v 13`): a load `l64` of `HEAP[t + i]`,
a store `s64` at the same address, and the updated array is the same offset
(`set 18 (v 2)`). A body returns a `ControlFlow`: a tag, then the words of the next state or
those of the result. -/

/--
info: fn carry_pass_loop_body 4 20
  (if (cmp ult (v 0) (v 1))
    (set 8 (c 1))
    (set 9 (v 0))
    (set 10 (b add (v 0) (c 1)))
    (set 11 (v 1))
   else
    (set 8 (c 0))
    (set 9 (c 0))
    (set 10 (v 0))
    (set 11 (v 1))
  )
  (set 4 (v 8))
  (set 5 (v 9))
  (set 6 (v 10))
  (set 7 (v 11))
  (set 12 (v 4))
  (set 13 (v 5))
  (if (cmp eq (v 12) (c 0))
    (ret (c 1) (c 0) (c 0) (c 0) (c 0) (v 2) (v 3))
   else
    (if (cmp eq (v 12) (c 1))
      (set 15 (l64 0 (b add (b add (v 2) (b mul (v 13) (c 1))) (c 0))))
      (set 14 (v 15))
      (set 16 (b add (v 14) (v 3)))
      (set 17 (b and (v 16) (c 255)))
      (s64 0 (b add (b add (v 2) (b mul (v 13) (c 1))) (c 0)) (v 17))
      (set 18 (v 2))
      (set 19 (b shr (v 16) (c 8)))
      (ret (c 0) (v 6) (v 7) (v 18) (v 19) (c 0) (c 0))
    )
  )
-/
#guard_msgs in
#eval showL "carry_pass_loop_body"

/-! Whether a function owns an array is its **summary**, which the compiler infers and the
theorem is stated with (`lSumm`): the parameters it *consumes* (by position: it stores into
their blocks, so its caller hands over a block it no longer reads, or a copy), and the
positions of its result which *own* their block (the word, the size of the block). The
functions which update an array they are given by value consume it; `mul_limbs`, which borrows
its arguments, and the functions on words consume nothing. -/

#guard (lSumm "carry_pass").consumed == [0] && (lSumm "carry_pass").owned == [(0, 4)]
#guard (lSumm "carry_pass_loop_body").consumed == [1]
#guard (lSumm "carry").consumed == [0] && (lSumm "carry").owned == [(0, 4)]
#guard (lSumm "to_limbs").consumed == [] && (lSumm "to_limbs").owned == [(0, 4)]
#guard (lSumm "mul_limbs").consumed == [] && (lSumm "mul_limbs").owned == [(0, 4)]
#guard (lSumm "inv_mod").consumed == [] && (lSumm "inv_mod").owned == []

/-! **The runs.** The results, and the arena up to `TOP`. -/

-- a new block: `to_limbs` returns its offset, `0` in an empty arena
#guard runL "to_limbs" [0x01020304] [] == some ([0], [4, 3, 2, 1])
-- a read leaves the arena as it is: the argument is the offset of the block
#guard runL "of_limbs" [0] [4, 3, 2, 1] == some ([0x01020304], [4, 3, 2, 1])
-- `carry_pass` stores into the block of its argument and returns its offset (and the carry)
#guard runL "carry_pass" [0] [300, 255, 2, 3] == some ([0, 0], [44, 0, 3, 3])
-- `mul_limbs` on the blocks at `0` and `4`: the product is a new block, at `8`
-- (`[252, 255, 255, 255]` is `P + 1`: the limbs of `3 · 3⁻¹`, below `2^8` but not below `P`)
#guard runL "mul_limbs" [0, 4] [3, 0, 0, 0, 0x54, 0x55, 0x55, 0x55] ==
  some ([8], [3, 0, 0, 0, 0x54, 0x55, 0x55, 0x55, 252, 255, 255, 255])
-- and the model says the same of the limbs
#guard limbs? (mul_limbs (Array.make 4#usize [3#u64, 0#u64, 0#u64, 0#u64])
  (Array.make 4#usize [0x54#u64, 0x55#u64, 0x55#u64, 0x55#u64])) == some [252, 255, 255, 255]
-- nothing is freed: the 64 blocks of an inversion are 256 words, the `Nb` of `inv_mod_l`
#guard (runL "inv_mod" [3] [] 256).map (fun r => (r.1, r.2.length)) == some ([1431655764], 256)
-- with a word less, the allocation aborts
#guard (runL "inv_mod" [3] [] 255).isNone

/-! **The theorem, on arrays.** The contract represents an array by the offset of a block
holding its elements. For `[u64; 4]`, at the layout `block word 4` the compiler gives it, this
is `Limbs`: -/

/-- The limbs of `a` are the four words of the arena at the offset `off`, below `TOP` -/
def Limbs (mem : L.Mem) (off : Nat) (a : Array U64 4#usize) : Prop :=
  off + 4 ≤ top mem ∧
    ∀ (i : Nat) (hi : i < a.val.length), (heap mem)[off + i]?.getD 0 = UInt64.ofBitVec (a.val[i]).bv

theorem rep_limbs (mem : L.Mem) (a : Array U64 4#usize) (ws : List L.Word) :
    Rep ((WEnv.closed (N := TypeName)).instW [] []) mem (.block .word 4) LimbsT a ws ↔
      ∃ off, ws = [UInt64.ofNat off] ∧ Limbs mem off a := by
  rw [Rep_block]
  constructor
  · rintro ⟨off, rfl, hlen, htop, hel⟩
    refine ⟨off, rfl, by simpa [Layout.size] using htop, fun i hi => ?_⟩
    have := hel i hi
    rw [Rep_scalar, scalarWord_u64] at this
    simpa [heapWords, Layout.size] using this
  · rintro ⟨off, rfl, htop, hel⟩
    refine ⟨off, rfl, by simp, by simpa [Layout.size] using htop, fun i hi => ?_⟩
    rw [Rep_scalar, scalarWord_u64]
    simpa [heapWords, Layout.size] using hel i hi

/-- **End to end, on arrays.** Whenever the Rust function `mul_limbs` (its model) returns `r`
on `a` and `b`: on the offsets `pa` and `pb` of two blocks of the arena holding their limbs,
in an arena with enough free words, the L function `mul_limbs` returns the offset `pr` of a
block holding the limbs of `r`, the memory only extended: the blocks of `a` and `b`, and
everything else below the old `TOP`, are as they were, so the block at `pr` is a new one. -/
theorem mul_limbs_l (hplat : System.Platform.numBits = 64) (a b r : Array U64 4#usize)
    (hv : mul_limbs a b = .ok r) :
    ∃ Nb, ∀ (mem : L.Mem) (pa pb : Nat), ArenaOK mem → Limbs mem pa a → Limbs mem pb b → Nb ≤ free mem →
      ∃ n mem' pr, L.run lProg n lDefs[14].name [UInt64.ofNat pa, UInt64.ofNat pb] mem =
          .ok ([UInt64.ofNat pr], mem') ∧ MemExt mem mem' ∧ Limbs mem' pr r := by
  have h : CalleeOKR (inputs := [LimbsT, LimbsT]) (τ := LimbsT) WEnv.closed [] [] lProg lDefs[14].name
      (lSumm lDefs[14].name) (fun xs => mul_limbs.deep.denote xs) := l_correct hplat 14 (by decide)
  -- `mul_limbs` reads its arguments: it consumes none
  obtain ⟨ls, l, hls, hl, hrun⟩ := calleeOKR_plain h (by native_decide)
  -- the layouts: a block of four words each
  cases hl
  cases hls
  obtain ⟨Nb, hNb⟩ := hrun (a ::ₑ b ::ₑ .nil) r (by
    show Option.ofResult (mul_limbs.deep.denote (a ::ₑ b ::ₑ .nil)) = some r
    rw [ofResult_eq_some, ← mul_limbs.deep_eq]; exact hv)
  refine ⟨Nb, fun mem pa pb hok ha hb hfree => ?_⟩
  -- the arguments, represented by their offsets
  have repF : ∀ (x : Array U64 4#usize) (p : Nat), Limbs mem p x →
      RepF ((WEnv.closed (N := TypeName)).instW [] []) (fun _ => False) mem (.block .word 4) LimbsT x
        [UInt64.ofNat p] := fun x p hx =>
    RepF.of_rep WEnv.closed [] [] rfl (l := .block .word 4) rfl hok ((rep_limbs mem x _).mpr ⟨p, rfl, hx⟩)
      (fun _ _ h => h.elim)
  obtain ⟨n, mem', ws', hrun', hext, hrep⟩ := hNb mem [UInt64.ofNat pa, UInt64.ofNat pb] hok
    ⟨[UInt64.ofNat pa], [UInt64.ofNat pb], repF a pa ha, ⟨[UInt64.ofNat pb], [], repF b pb hb, rfl, rfl⟩, rfl⟩ hfree
  -- the result, an offset
  obtain ⟨pr, rfl, hr⟩ := (rep_limbs mem' r ws').mp hrep
  exact ⟨n, mem', pr, hrun', hext, hr⟩

/-! ## 8. To con-agua, and to x64

`#deep_l "file.l" modinv` (`GenL.lean`) writes the program as text for con-agua, whose own
verified compiler takes it to x86-64 (`L/run.sh` runs the samples on its interpreter and
assembles them). The driver behind `#deep_l` (`compileCrate`, a worklist over the instances of
a crate) is not in the theorem; that it gives the program of the theorem is checked here: the
same function at each name. -/

def fns : List (AnyDeep TypeName FunName GlobalName) := [
  ⟨ctorName GlobalName.P, 0, 0, _, _, _, P.deep⟩,
  ⟨ctorName FunName.to_limbs_loop_body, 0, 0, _, _, _, to_limbs_loop.body.deep⟩,
  ⟨ctorName FunName.to_limbs_loop, 0, 0, _, _, _, to_limbs_loop.deep⟩,
  ⟨ctorName FunName.to_limbs, 0, 0, _, _, _, to_limbs.deep⟩,
  ⟨ctorName FunName.of_limbs_loop_body, 0, 0, _, _, _, of_limbs_loop.body.deep⟩,
  ⟨ctorName FunName.of_limbs_loop, 0, 0, _, _, _, of_limbs_loop.deep⟩,
  ⟨ctorName FunName.of_limbs, 0, 0, _, _, _, of_limbs.deep⟩,
  ⟨ctorName FunName.carry_pass_loop_body, 0, 0, _, _, _, carry_pass_loop.body.deep⟩,
  ⟨ctorName FunName.carry_pass_loop, 0, 0, _, _, _, carry_pass_loop.deep⟩,
  ⟨ctorName FunName.carry_pass, 0, 0, _, _, _, carry_pass.deep⟩,
  ⟨ctorName FunName.carry_loop_body, 0, 0, _, _, _, carry_loop.body.deep⟩,
  ⟨ctorName FunName.carry_loop, 0, 0, _, _, _, carry_loop.deep⟩,
  ⟨ctorName FunName.carry, 0, 0, _, _, _, carry.deep⟩,
  ⟨ctorName FunName.mul_limbs_loop0_loop0_body, 0, 0, _, _, _, mul_limbs_loop0_loop0.body.deep⟩,
  ⟨ctorName FunName.mul_limbs_loop0_loop0, 0, 0, _, _, _, mul_limbs_loop0_loop0.deep⟩,
  ⟨ctorName FunName.mul_limbs_loop0_body, 0, 0, _, _, _, mul_limbs_loop0.body.deep⟩,
  ⟨ctorName FunName.mul_limbs_loop0, 0, 0, _, _, _, mul_limbs_loop0.deep⟩,
  ⟨ctorName FunName.mul_limbs, 0, 0, _, _, _, mul_limbs.deep⟩,
  ⟨ctorName FunName.pow_limbs_loop_body, 0, 0, _, _, _, pow_limbs_loop.body.deep⟩,
  ⟨ctorName FunName.pow_limbs_loop, 0, 0, _, _, _, pow_limbs_loop.deep⟩,
  ⟨ctorName FunName.pow_limbs, 0, 0, _, _, _, pow_limbs.deep⟩,
  ⟨ctorName FunName.mul_mod, 0, 0, _, _, _, mul_mod.deep⟩,
  ⟨ctorName FunName.pow_mod, 0, 0, _, _, _, pow_mod.deep⟩,
  ⟨ctorName FunName.inv_mod, 0, 0, _, _, _, inv_mod.deep⟩]

#guard (compileCrate fns).failures.isEmpty
#guard lDefs.length == fns.length
#guard lDefs.all fun d => ((compileCrate fns).prog.lookup d.name).map reprStr == (lProg.lookup d.name).map reprStr

/-! **What it all rests on.** The Lean kernel; `propext`, `Classical.choice`, `Quot.sound` and
the axioms of `bv_decide` for the compilers' theorems; one evaluation by the compiled code
for `l_correct` (`native_decide`: the check of all the definitions, `l_check`: their IR, their
call sites, their compilation to L, their names); the translation of Rust to the model (Charon and Aeneas), which
every proof about the model trusts; and, from L down, con-agua's theorem and its trust base. -/

end modinv
