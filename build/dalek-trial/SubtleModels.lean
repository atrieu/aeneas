module
public import Curve25519Dalek.Deep
public import ForHumans.Specs.External.Subtle.Contract
@[expose] public section

/-! # Lean models of the operations of `subtle`

The repository declares the functions of `subtle` it calls as opaque constants with a contract
each (`ForHumans/Specs/External/Subtle/Contract.lean`), but for three default methods given
with their bodies. The compilers of the deep terms need a body for each function of the
program: this file gives one to the operations on scalars (the `Choice` operators and
conversions, `ct_eq` on `u8` and `u16`, `conditional_select`, `conditional_assign` and
`conditional_swap` on `u8`, `u32`, `u64`), to `ct_eq` on slices of bytes, to
`conditional_select` on arrays of 32 bytes (the instances the crate calls these two generic
functions at: each is a function of the closed world, `f__types__instances`) and to
`CtOption::new` (the constructor of the structure `CtOption<T>`, described from its Lean
model), as

- a Lean model `f.model`, written without a branch on the secret (`conditional_select a b c` is
  `a ^ (mask & (a ^ b))`, the mask `c * MAX`, as `subtle` computes it from `-(c as i8)`);
- its deep term `f.deep`, which the compilers pick up as the body of the function `f` of the
  closed world (`#deep_c`, `#deep_l`), with `f.model_eq`: it denotes the model;
- `f.model_spec`: the model meets the contract of `f`.

The opaque constant and its model are related by an assumption, `subtle.Models` (each function
is its model): the contracts of the repository follow from it (`subtle.Models.*`), it is what
a correctness theorem of the compiled program would assume of these functions in place of
`RustAx.subtle`. -/

open Aeneas Aeneas.Std Result Aeneas.Std.WP Aeneas.Deep

-- the functions of the closed world for the instances of generic functions are named
-- `f__types__instances`, and so are their models
set_option linter.style.nameCheck false

namespace Curve25519Dalek

local notation "U8T" => Ty.scalar (ScalarTy.u UScalarTy.U8)
local notation "UsizeT" => Ty.scalar (ScalarTy.u UScalarTy.Usize)
local notation "BytesT" => Ty.array (Ty.scalar (ScalarTy.u UScalarTy.U8)) (CArg.lit 32 (by decide))
local notation "DeepExpr" => Expr TypeName FunName GlobalName
-- the variables of a context, the most recently bound first
local notation "x0" => Expr.var Var.zero
local notation "x1" => Expr.var (Var.succ Var.zero)
local notation "x2" => Expr.var (Var.succ (Var.succ Var.zero))
local notation "x3" => Expr.var (Var.succ (Var.succ (Var.succ Var.zero)))
local notation "x4" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ Var.zero))))
local notation "x5" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))))
local notation "x6" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero))))))
local notation "x7" =>
  Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))))))

/-! ## The `Choice` operators and conversions -/

def subtle.Choice.unwrap_u8.model (c : subtle.Choice) : Result Std.U8 := ok c
def subtle.Choice.unwrap_u8.deep : DeepExpr ⟨[], []⟩ [U8T] (.result U8T) := .ok (.var .zero)
theorem subtle.Choice.unwrap_u8.model_eq (c : subtle.Choice) :
    subtle.Choice.unwrap_u8.model c = subtle.Choice.unwrap_u8.deep.denote (c ::ₑ .nil) := by deep_rfl

def Bool.Insts.CoreConvertFromChoice.from.model (c : subtle.Choice) : Result Bool := ok (c != 0#u8)
def Bool.Insts.CoreConvertFromChoice.from.deep : DeepExpr ⟨[], []⟩ [U8T] (.result .bool) :=
  .ok (.bne (.var .zero) (.uscalarLit .U8 0 (by decide)))
theorem Bool.Insts.CoreConvertFromChoice.from.model_eq (c : subtle.Choice) :
    Bool.Insts.CoreConvertFromChoice.from.model c =
      Bool.Insts.CoreConvertFromChoice.from.deep.denote (c ::ₑ .nil) := by deep_rfl

def subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.model (a b : subtle.Choice) :
    Result subtle.Choice := ok (a &&& b)
def subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.deep :
    DeepExpr ⟨[], []⟩ [U8T, U8T] (.result U8T) :=
  .ok (.scalarBitop .and (.u .U8) (.var .zero) (.var (.succ .zero)))
theorem subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.model_eq (a b : subtle.Choice) :
    subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.model a b =
      subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.deep.denote (a ::ₑ b ::ₑ .nil) := by
  deep_rfl

def subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.model (a b : subtle.Choice) :
    Result subtle.Choice := ok (a ||| b)
def subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.deep :
    DeepExpr ⟨[], []⟩ [U8T, U8T] (.result U8T) :=
  .ok (.scalarBitop .or (.u .U8) (.var .zero) (.var (.succ .zero)))
theorem subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.model_eq (a b : subtle.Choice) :
    subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.model a b =
      subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.deep.denote (a ::ₑ b ::ₑ .nil) := by
  deep_rfl

def subtle.Choice.Insts.CoreOpsBitNotChoice.not.model (c : subtle.Choice) : Result subtle.Choice :=
  ok (1#u8 &&& ~~~c)
def subtle.Choice.Insts.CoreOpsBitNotChoice.not.deep : DeepExpr ⟨[], []⟩ [U8T] (.result U8T) :=
  .ok (.scalarBitop .and (.u .U8) (.uscalarLit .U8 1 (by decide)) (.bitNot (.u .U8) (.var .zero)))
theorem subtle.Choice.Insts.CoreOpsBitNotChoice.not.model_eq (c : subtle.Choice) :
    subtle.Choice.Insts.CoreOpsBitNotChoice.not.model c =
      subtle.Choice.Insts.CoreOpsBitNotChoice.not.deep.denote (c ::ₑ .nil) := by deep_rfl

def subtle.Choice.Insts.CoreConvertFromU8.from.model (input : Std.U8) : Result subtle.Choice :=
  ok input
def subtle.Choice.Insts.CoreConvertFromU8.from.deep : DeepExpr ⟨[], []⟩ [U8T] (.result U8T) :=
  .ok (.var .zero)
theorem subtle.Choice.Insts.CoreConvertFromU8.from.model_eq (input : Std.U8) :
    subtle.Choice.Insts.CoreConvertFromU8.from.model input =
      subtle.Choice.Insts.CoreConvertFromU8.from.deep.denote (input ::ₑ .nil) := by deep_rfl

/-! ## `ct_eq`: the comparison as a byte -/

/-- `ct_eq` on an unsigned scalar: `1` when the operands are equal, `0` otherwise -/
def ctEqModel (ty : UScalarTy) (a b : UScalar ty) : Result subtle.Choice :=
  ok (UScalar.cast_fromBool .U8 (decide (a = b)))

def ctEqDeep (ty : UScalarTy) :
    DeepExpr ⟨[], []⟩ [.scalar (.u ty), .scalar (.u ty)] (.result U8T) :=
  .ok (.castFromBool (.u .U8) (.decide (.eq (.var .zero) (.var (.succ .zero)))))

theorem ctEqModel_eq (ty : UScalarTy) (a b : UScalar ty) :
    ctEqModel ty a b = (ctEqDeep ty).denote (a ::ₑ b ::ₑ .nil) := by deep_rfl

def U8.Insts.SubtleConstantTimeEq.ct_eq.model := ctEqModel .U8
def U8.Insts.SubtleConstantTimeEq.ct_eq.deep := ctEqDeep .U8
def U16.Insts.SubtleConstantTimeEq.ct_eq.model := ctEqModel .U16
def U16.Insts.SubtleConstantTimeEq.ct_eq.deep := ctEqDeep .U16

/-! ## `conditional_select`, `conditional_assign`, `conditional_swap`: through a mask -/

/-- The mask of a choice at an unsigned scalar type: `choice * MAX`, all ones for `1` and zero
for `0` (the multiplication overflows on another choice: the model fails) -/
def maskE {Γ : List (Ty TypeName)} (ty : UScalarTy) (max : Nat) (h : max ≤ UScalar.cMax ty)
    (choice : DeepExpr ⟨[], []⟩ Γ U8T) : DeepExpr ⟨[], []⟩ Γ (.result (.scalar (.u ty))) :=
  .scalarBinop .mul (.u ty) (.cast (.u .U8) (.u ty) choice) (.uscalarLit ty max h)

/-- `conditional_select a b choice` (and `conditional_assign`): `a ^ (mask & (a ^ b))` -/
def selectModel (ty : UScalarTy) (max : Nat) (h : max ≤ UScalar.cMax ty) (a b : UScalar ty)
    (choice : subtle.Choice) : Result (UScalar ty) := do
  let m ← UScalar.cast ty choice * UScalar.ofNat max h
  ok (a ^^^ (m &&& (a ^^^ b)))

def selectDeep (ty : UScalarTy) (max : Nat) (h : max ≤ UScalar.cMax ty) :
    DeepExpr ⟨[], []⟩ [.scalar (.u ty), .scalar (.u ty), U8T] (.result (.scalar (.u ty))) :=
  .bind (maskE ty max h (.var (.succ (.succ .zero)))) .var
    (.ok (.scalarBitop .xor (.u ty) (.var (.succ .zero))
      (.scalarBitop .and (.u ty) (.var .zero)
        (.scalarBitop .xor (.u ty) (.var (.succ .zero)) (.var (.succ (.succ .zero)))))))

theorem selectModel_eq (ty : UScalarTy) (max : Nat) (h : max ≤ UScalar.cMax ty) (a b : UScalar ty)
    (choice : subtle.Choice) :
    selectModel ty max h a b choice = (selectDeep ty max h).denote (a ::ₑ b ::ₑ choice ::ₑ .nil) := by
  deep_rfl

/-- `conditional_swap a b choice`: `t = mask & (a ^ b)`, then `(a ^ t, b ^ t)` -/
def swapModel (ty : UScalarTy) (max : Nat) (h : max ≤ UScalar.cMax ty) (a b : UScalar ty)
    (choice : subtle.Choice) : Result (UScalar ty × UScalar ty) := do
  let m ← UScalar.cast ty choice * UScalar.ofNat max h
  ok (a ^^^ (m &&& (a ^^^ b)), b ^^^ (m &&& (a ^^^ b)))

def swapDeep (ty : UScalarTy) (max : Nat) (h : max ≤ UScalar.cMax ty) :
    DeepExpr ⟨[], []⟩ [.scalar (.u ty), .scalar (.u ty), U8T]
      (.result (.tuple [.scalar (.u ty), .scalar (.u ty)])) :=
  .bind (maskE ty max h (.var (.succ (.succ .zero)))) .var
    (.ok (.tuple (.cons
      (.scalarBitop .xor (.u ty) (.var (.succ .zero))
        (.scalarBitop .and (.u ty) (.var .zero)
          (.scalarBitop .xor (.u ty) (.var (.succ .zero)) (.var (.succ (.succ .zero))))))
      (.cons
        (.scalarBitop .xor (.u ty) (.var (.succ (.succ .zero)))
          (.scalarBitop .and (.u ty) (.var .zero)
            (.scalarBitop .xor (.u ty) (.var (.succ .zero)) (.var (.succ (.succ .zero))))))
        .nil))))

theorem swapModel_eq (ty : UScalarTy) (max : Nat) (h : max ≤ UScalar.cMax ty) (a b : UScalar ty)
    (choice : subtle.Choice) :
    swapModel ty max h a b choice = (swapDeep ty max h).denote (a ::ₑ b ::ₑ choice ::ₑ .nil) := by
  deep_rfl

def U8.Insts.SubtleConditionallySelectable.conditional_select.model := selectModel .U8 255 (by decide)
def U8.Insts.SubtleConditionallySelectable.conditional_select.deep := selectDeep .U8 255 (by decide)
def U8.Insts.SubtleConditionallySelectable.conditional_assign.model := selectModel .U8 255 (by decide)
def U8.Insts.SubtleConditionallySelectable.conditional_assign.deep := selectDeep .U8 255 (by decide)
def U8.Insts.SubtleConditionallySelectable.conditional_swap.model := swapModel .U8 255 (by decide)
def U8.Insts.SubtleConditionallySelectable.conditional_swap.deep := swapDeep .U8 255 (by decide)

def U32.Insts.SubtleConditionallySelectable.conditional_select.model :=
  selectModel .U32 4294967295 (by decide)
def U32.Insts.SubtleConditionallySelectable.conditional_select.deep :=
  selectDeep .U32 4294967295 (by decide)
def U32.Insts.SubtleConditionallySelectable.conditional_assign.model :=
  selectModel .U32 4294967295 (by decide)
def U32.Insts.SubtleConditionallySelectable.conditional_assign.deep :=
  selectDeep .U32 4294967295 (by decide)
def U32.Insts.SubtleConditionallySelectable.conditional_swap.model :=
  swapModel .U32 4294967295 (by decide)
def U32.Insts.SubtleConditionallySelectable.conditional_swap.deep :=
  swapDeep .U32 4294967295 (by decide)

def U64.Insts.SubtleConditionallySelectable.conditional_select.model :=
  selectModel .U64 18446744073709551615 (by decide)
def U64.Insts.SubtleConditionallySelectable.conditional_select.deep :=
  selectDeep .U64 18446744073709551615 (by decide)
def U64.Insts.SubtleConditionallySelectable.conditional_assign.model :=
  selectModel .U64 18446744073709551615 (by decide)
def U64.Insts.SubtleConditionallySelectable.conditional_assign.deep :=
  selectDeep .U64 18446744073709551615 (by decide)
def U64.Insts.SubtleConditionallySelectable.conditional_swap.model :=
  swapModel .U64 18446744073709551615 (by decide)
def U64.Insts.SubtleConditionallySelectable.conditional_swap.deep :=
  swapDeep .U64 18446744073709551615 (by decide)

/-! ## `ct_eq` on slices of bytes

The instance of the generic `ct_eq` on slices the crate calls: at `u8`. As `subtle`: the
lengths (public) are compared first, then every byte is read and the comparisons are
accumulated in a byte, without a branch on them. -/

def Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.model
    (a b : Slice Std.U8) : Result subtle.Choice :=
  if a.len = b.len then
    loop (fun ((i, x) : Std.Usize × Std.U8) =>
      if i < a.len then do
        let ai ← Slice.index_usize a i
        let bi ← Slice.index_usize b i
        let i1 ← i + 1#usize
        ok (ControlFlow.cont (i1, x &&& UScalar.cast_fromBool .U8 (decide (ai = bi))))
      else ok (ControlFlow.done x))
      (0#usize, 1#u8)
  else ok 0#u8

def Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.deep :
    DeepExpr ⟨[], []⟩ [.slice U8T, .slice U8T] (.result U8T) :=
  -- the lengths: `la :: a :: b`, then `lb :: la :: a :: b`
  .let_ (.call (.prim .sliceLen) [U8T] [] [.slice U8T] UsizeT rfl rfl (.cons x0 .nil)) .var
  (.let_ (.call (.prim .sliceLen) [U8T] [] [.slice U8T] UsizeT rfl rfl (.cons x2 .nil)) .var
  (.ite (.eq x1 x0)
    (.loop
      -- the state `(i, x)`: `i :: x :: lb :: la :: a :: b`
      (.lam (.tuple [UsizeT, U8T]) (.tuple (.cons .var (.cons .var .nil)))
        (.ite (.lt x0 x3)
          (.bind (.call (.prim .sliceIndex) [U8T] [] [.slice U8T, UsizeT] (.result U8T) rfl rfl
              (.cons x4 (.cons x0 .nil))) .var
          -- `ai :: i :: x :: lb :: la :: a :: b`
          (.bind (.call (.prim .sliceIndex) [U8T] [] [.slice U8T, UsizeT] (.result U8T) rfl rfl
              (.cons x6 (.cons x1 .nil))) .var
          -- `bi :: ai :: i :: x :: …`
          (.bind (.scalarBinop .add (.u .Usize) x2 (.uscalarLit .Usize 1 (by decide))) .var
          -- `i1 :: bi :: ai :: i :: x :: …`
          (.ok (.continue_ (.tuple [UsizeT, U8T]) U8T
            (.tuple (.cons x0
              (.cons (.scalarBitop .and (.u .U8) x4 (.castFromBool (.u .U8) (.decide (.eq x2 x1))))
              .nil))))))))
          (.ok (.break_ (.tuple [UsizeT, U8T]) U8T x1))))
      (.tuple (.cons (.uscalarLit .Usize 0 (by decide)) (.cons (.uscalarLit .U8 1 (by decide)) .nil))))
    (.ok (.uscalarLit .U8 0 (by decide)))))

theorem Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.model_eq
    (a b : Slice Std.U8) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.model a b =
      Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.deep.denote
        (a ::ₑ b ::ₑ .nil) := by
  deep_rfl

/-! ## `conditional_select` on arrays of bytes

The instance of the generic `conditional_select` on arrays the crate calls: at `u8`, of length
32. Every byte is selected through the mask of the choice. -/

def Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.model
    (a b : Array Std.U8 32#usize) (choice : subtle.Choice) : Result (Array Std.U8 32#usize) := do
  let m ← UScalar.cast .U8 choice * UScalar.ofNat (ty := .U8) 255 (by decide)
  loop (fun ((i, out) : Std.Usize × Array Std.U8 32#usize) =>
    if i < 32#usize then do
      let ai ← Array.index_usize a i
      let bi ← Array.index_usize b i
      let out1 ← Array.update out i (ai ^^^ (m &&& (ai ^^^ bi)))
      let i1 ← i + 1#usize
      ok (ControlFlow.cont (i1, out1))
    else ok (ControlFlow.done out))
    (0#usize, Array.repeat 32#usize 0#u8)

def Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.deep :
    DeepExpr ⟨[], []⟩ [BytesT, BytesT, U8T] (.result BytesT) :=
  -- the result, the mask and the first index: `i0 :: m :: out0 :: a :: b :: choice`. The initial
  -- state of the loop is made of variables: the loop owns the array, and stores into it in
  -- place (the L compiler, phase L.5d G5)
  .let_ (.call (.prim .arrayRepeat) [U8T] [.lit 32 (by decide)] [U8T] BytesT rfl rfl
      (.cons (.uscalarLit .U8 0 (by decide)) .nil)) .var
  (.bind (maskE .U8 255 (by decide) x3) .var
  (.let_ (.uscalarLit .Usize 0 (by decide)) .var
  (.loop
    -- the state `(i, out)`: `i :: out :: i0 :: m :: out0 :: a :: b :: choice`
    (.lam (.tuple [UsizeT, BytesT]) (.tuple (.cons .var (.cons .var .nil)))
      (.ite (.lt x0 (.uscalarLit .Usize 32 (by decide)))
        (.bind (.call (.prim .arrayIndex) [U8T] [.lit 32 (by decide)] [BytesT, UsizeT] (.result U8T) rfl rfl
            (.cons x5 (.cons x0 .nil))) .var
        -- `ai :: i :: out :: i0 :: m :: out0 :: a :: b :: choice`
        (.bind (.call (.prim .arrayIndex) [U8T] [.lit 32 (by decide)] [BytesT, UsizeT] (.result U8T) rfl rfl
            (.cons x7 (.cons x1 .nil))) .var
        -- `bi :: ai :: i :: out :: i0 :: m :: …`
        (.bind (.call (.prim .arrayUpdate) [U8T] [.lit 32 (by decide)] [BytesT, UsizeT, U8T] (.result BytesT) rfl rfl
            (.cons x3 (.cons x2 (.cons
              (.scalarBitop .xor (.u .U8) x1 (.scalarBitop .and (.u .U8) x5 (.scalarBitop .xor (.u .U8) x1 x0)))
              .nil)))) .var
        -- `out1 :: bi :: ai :: i :: out :: …`
        (.bind (.scalarBinop .add (.u .Usize) x3 (.uscalarLit .Usize 1 (by decide))) .var
        -- `i1 :: out1 :: …`
        (.ok (.continue_ (.tuple [UsizeT, BytesT]) BytesT (.tuple (.cons x0 (.cons x1 .nil)))))))))
        (.ok (.break_ (.tuple [UsizeT, BytesT]) BytesT x1))))
    (.tuple (.cons x0 (.cons x2 .nil))))))

theorem Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.model_eq
    (a b : Array Std.U8 32#usize) (choice : subtle.Choice) :
    Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.model
        a b choice =
      Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.deep.denote
        (a ::ₑ b ::ₑ choice ::ₑ .nil) := by
  deep_rfl

/-! ## `CtOption::new`

`CtOption<T>` is a structure of `subtle`, with a value and a choice: the closed world
describes it from its Lean model (`deep_model_variants%`), and its constructor is the body of
`CtOption::new`, at every type. -/

def subtle.CtOption.new.model {T : Type} (value : T) (is_some : subtle.Choice) :
    Result (subtle.CtOption T) :=
  ok { value, is_some }

def subtle.CtOption.new.deep {T : Type} :
    DeepExpr ⟨[T], []⟩ [.var 0, U8T] (.result (.adt (.crate TypeName.subtle_CtOption) [.var 0] [])) :=
  .ok (.ctor (.crate TypeName.subtle_CtOption) 0 [.var 0] [] [.var 0, U8T] rfl
    (.cons x0 (.cons x1 .nil)))

theorem subtle.CtOption.new.model_eq {T : Type} (value : T) (is_some : subtle.Choice) :
    subtle.CtOption.new.model value is_some =
      (subtle.CtOption.new.deep (T := T)).denote (value ::ₑ is_some ::ₑ .nil) := by
  deep_rfl

/-! ## The models meet the contracts -/

theorem subtle.Choice.unwrap_u8.model_spec (c : subtle.Choice) :
    subtle.Choice.unwrap_u8.model c ⦃ r => r = c ⦄ := by
  simp [subtle.Choice.unwrap_u8.model]

theorem Bool.Insts.CoreConvertFromChoice.from.model_spec (c : subtle.Choice) :
    Bool.Insts.CoreConvertFromChoice.from.model c ⦃ b => b = (c != 0#u8) ⦄ := by
  simp [Bool.Insts.CoreConvertFromChoice.from.model]

theorem subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.model_spec (a b : subtle.Choice)
    (ha : a.IsValid) (hb : b.IsValid) :
    subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.model a b ⦃ c => c.IsValid ∧ c = a &&& b ⦄ := by
  simp only [subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.model, spec_ok, and_true]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.model_spec (a b : subtle.Choice)
    (ha : a.IsValid) (hb : b.IsValid) :
    subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.model a b ⦃ c => c.IsValid ∧ c = a ||| b ⦄ := by
  simp only [subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.model, spec_ok, and_true]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem subtle.Choice.Insts.CoreOpsBitNotChoice.not.model_spec (c : subtle.Choice) (hc : c.IsValid) :
    subtle.Choice.Insts.CoreOpsBitNotChoice.not.model c ⦃ r => r.IsValid ∧ r = 1#u8 &&& ~~~c ⦄ := by
  simp only [subtle.Choice.Insts.CoreOpsBitNotChoice.not.model, spec_ok, and_true]
  rcases hc with rfl | rfl <;> decide

theorem subtle.Choice.Insts.CoreConvertFromU8.from.model_spec (input : Std.U8)
    (h : input = 0#u8 ∨ input = 1#u8) :
    subtle.Choice.Insts.CoreConvertFromU8.from.model input ⦃ c => c.IsValid ∧ c = input ⦄ := by
  simp only [subtle.Choice.Insts.CoreConvertFromU8.from.model, spec_ok, and_true]
  exact h

theorem ctEqModel_spec (ty : UScalarTy) (a b : UScalar ty) :
    ctEqModel ty a b ⦃ c => c.IsValid ∧ c = if a = b then 1#u8 else 0#u8 ⦄ := by
  simp only [ctEqModel, spec_ok]
  by_cases h : a = b <;> simp [h, subtle.Choice.IsValid] <;> decide

theorem selectModel_spec_u8 (a b : Std.U8) (choice : subtle.Choice) (hc : choice.IsValid) :
    selectModel .U8 255 (by decide) a b choice ⦃ r =>
      (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) ⦄ := by
  unfold selectModel
  rcases hc with rfl | rfl
  · step as ⟨m, hm⟩
    have hm' : m = 0#u8 := by scalar_tac
    subst hm'
    refine ⟨?_, fun h => absurd h (by decide)⟩
    bv_tac 8
  · step as ⟨m, hm⟩
    have hm' : m = 255#u8 := by scalar_tac
    subst hm'
    refine ⟨fun h => absurd h (by decide), ?_⟩
    bv_tac 8

theorem swapModel_spec_u8 (a b : Std.U8) (choice : subtle.Choice) (hc : choice.IsValid) :
    swapModel .U8 255 (by decide) a b choice ⦃ r =>
      (choice = 0#u8 → r = (a, b)) ∧ (choice = 1#u8 → r = (b, a)) ⦄ := by
  unfold swapModel
  rcases hc with rfl | rfl
  · step as ⟨m, hm⟩
    have hm' : m = 0#u8 := by scalar_tac
    subst hm'
    refine ⟨?_, ?_, fun h => absurd h (by decide)⟩ <;> bv_tac 8
  · step as ⟨m, hm⟩
    have hm' : m = 255#u8 := by scalar_tac
    subst hm'
    refine ⟨fun h => absurd h (by decide), ?_, ?_⟩ <;> bv_tac 8

theorem selectModel_spec_u32 (a b : Std.U32) (choice : subtle.Choice) (hc : choice.IsValid) :
    selectModel .U32 4294967295 (by decide) a b choice ⦃ r =>
      (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) ⦄ := by
  unfold selectModel
  rcases hc with rfl | rfl
  · step as ⟨m, hm⟩
    have hm' : m = 0#u32 := by scalar_tac
    subst hm'
    refine ⟨?_, fun h => absurd h (by decide)⟩
    bv_tac 32
  · step as ⟨m, hm⟩
    have hm' : m = 4294967295#u32 := by scalar_tac
    subst hm'
    refine ⟨fun h => absurd h (by decide), ?_⟩
    bv_tac 32

theorem swapModel_spec_u32 (a b : Std.U32) (choice : subtle.Choice) (hc : choice.IsValid) :
    swapModel .U32 4294967295 (by decide) a b choice ⦃ r =>
      (choice = 0#u8 → r = (a, b)) ∧ (choice = 1#u8 → r = (b, a)) ⦄ := by
  unfold swapModel
  rcases hc with rfl | rfl
  · step as ⟨m, hm⟩
    have hm' : m = 0#u32 := by scalar_tac
    subst hm'
    refine ⟨?_, ?_, fun h => absurd h (by decide)⟩ <;> bv_tac 32
  · step as ⟨m, hm⟩
    have hm' : m = 4294967295#u32 := by scalar_tac
    subst hm'
    refine ⟨fun h => absurd h (by decide), ?_, ?_⟩ <;> bv_tac 32

theorem selectModel_spec_u64 (a b : Std.U64) (choice : subtle.Choice) (hc : choice.IsValid) :
    selectModel .U64 18446744073709551615 (by decide) a b choice ⦃ r =>
      (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) ⦄ := by
  unfold selectModel
  rcases hc with rfl | rfl
  · step as ⟨m, hm⟩
    have hm' : m = 0#u64 := by scalar_tac
    subst hm'
    refine ⟨?_, fun h => absurd h (by decide)⟩
    bv_tac 64
  · step as ⟨m, hm⟩
    have hm' : m = 18446744073709551615#u64 := by scalar_tac
    subst hm'
    refine ⟨fun h => absurd h (by decide), ?_⟩
    bv_tac 64

theorem swapModel_spec_u64 (a b : Std.U64) (choice : subtle.Choice) (hc : choice.IsValid) :
    swapModel .U64 18446744073709551615 (by decide) a b choice ⦃ r =>
      (choice = 0#u8 → r = (a, b)) ∧ (choice = 1#u8 → r = (b, a)) ⦄ := by
  unfold swapModel
  rcases hc with rfl | rfl
  · step as ⟨m, hm⟩
    have hm' : m = 0#u64 := by scalar_tac
    subst hm'
    refine ⟨?_, ?_, fun h => absurd h (by decide)⟩ <;> bv_tac 64
  · step as ⟨m, hm⟩
    have hm' : m = 18446744073709551615#u64 := by scalar_tac
    subst hm'
    refine ⟨fun h => absurd h (by decide), ?_, ?_⟩ <;> bv_tac 64

/-- `ct_eq` on slices of bytes: `1` on equal slices, `0` otherwise (the contract of the generic
function, at this instance) -/
theorem Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.model_spec
    (a b : Slice Std.U8) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.model a b ⦃ c =>
      c.IsValid ∧ (a = b → c = 1#u8) ∧ (a ≠ b → c = 0#u8) ⦄ := by
  unfold Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.model
  by_cases hlen : a.len = b.len
  · rw [ite_eq_left hlen]
    have hlen' : a.val.length = b.val.length := by
      have := congrArg UScalar.val hlen; simpa using this
    -- the accumulator is `1` while the bytes read are equal, `0` once two differ
    apply loop.spec_decr_nat (fun (p : Std.Usize × Std.U8) => a.val.length - p.1.val)
      (fun p => p.1.val ≤ a.val.length ∧
        ((p.2 = 1#u8 ∧ ∀ j, j < p.1.val → a.val[j]? = b.val[j]?) ∨
         (p.2 = 0#u8 ∧ ∃ j, j < p.1.val ∧ a.val[j]? ≠ b.val[j]?)))
    · rintro ⟨i, x⟩ ⟨hi, hx⟩
      simp only at hi hx ⊢
      by_cases hlt : i < a.len
      · rw [ite_eq_left hlt]
        have hia : i.val < a.val.length := by scalar_tac
        step as ⟨ai, hai⟩
        step as ⟨bi, hbi⟩
        step as ⟨i1, hi1⟩
        have ha : a.val[i.val]? = some ai := by simp [hai, hia]
        have hb : b.val[i.val]? = some bi := by simp [hbi, ← hlen', hia]
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rcases hx with ⟨rfl, hx⟩ | ⟨rfl, j, hj, hx⟩
        · by_cases hab : ai = bi
          · left
            refine ⟨by simp [hab]; decide, fun j hj => ?_⟩
            by_cases hji : j = i.val
            · subst hji; rw [ha, hb, hab]
            · exact hx j (by scalar_tac)
          · right
            refine ⟨by simp [hab]; decide, i.val, by scalar_tac, ?_⟩
            rw [ha, hb]; simpa using hab
        · right
          refine ⟨by bv_tac 8, j, by scalar_tac, hx⟩
      · rw [ite_eq_right hlt]
        have hia : i.val = a.val.length := by scalar_tac
        rcases hx with ⟨rfl, hx⟩ | ⟨rfl, j, hj, hx⟩
        · refine (spec_ok _).mpr ⟨Or.inr rfl, fun _ => rfl, fun hne => absurd ?_ hne⟩
          apply Slice.ext
          apply List.ext_getElem? fun j => ?_
          by_cases hj : j < a.val.length
          · exact hx j (by omega)
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        · exact (spec_ok _).mpr ⟨Or.inl rfl, fun hab => absurd (by rw [hab]) hx, fun _ => rfl⟩
    · exact ⟨by simp, Or.inl ⟨rfl, fun j hj => absurd hj (by simp)⟩⟩
  · rw [ite_eq_right hlen]
    exact (spec_ok _).mpr ⟨Or.inl rfl, fun hab => absurd (by rw [hab]) hlen, fun _ => rfl⟩

/-- The loop of `conditional_select` on arrays of bytes computes the array `src`, when each of
its bytes is the one the mask selects -/
theorem arraySelectLoop_spec (m : Std.U8) (a b src : Array Std.U8 32#usize)
    (hsrc : ∀ j, j < 32 → ∀ x y, a.val[j]? = some x → b.val[j]? = some y →
      src.val[j]? = some (x ^^^ (m &&& (x ^^^ y)))) :
    loop (fun ((i, out) : Std.Usize × Array Std.U8 32#usize) =>
      if i < 32#usize then do
        let ai ← Array.index_usize a i
        let bi ← Array.index_usize b i
        let out1 ← Array.update out i (ai ^^^ (m &&& (ai ^^^ bi)))
        let i1 ← i + 1#usize
        ok (ControlFlow.cont (i1, out1))
      else ok (ControlFlow.done out))
      (0#usize, Array.repeat 32#usize 0#u8) ⦃ r => r = src ⦄ := by
  apply loop.spec_decr_nat (fun (p : Std.Usize × Array Std.U8 32#usize) => 32 - p.1.val)
    (fun p => p.1.val ≤ 32 ∧ ∀ j, j < p.1.val → p.2.val[j]? = src.val[j]?)
  · rintro ⟨i, out⟩ ⟨hi, hout⟩
    simp only at hi hout ⊢
    by_cases hlt : i < 32#usize
    · rw [ite_eq_left hlt]
      have hi32 : i.val < 32 := by scalar_tac
      step as ⟨ai, hai⟩
      step as ⟨bi, hbi⟩
      step as ⟨out1, hout1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      have ha : a.val[i.val]? = some ai := by simp [hai, hi32]
      have hb : b.val[i.val]? = some bi := by simp [hbi, hi32]
      subst hout1
      by_cases hji : j = i.val
      · subst hji
        rw [hsrc i.val hi32 ai bi ha hb]
        simp [hi32]
      · have := hout j (by scalar_tac)
        simp [List.getElem?_set, this]
        omega
    · rw [ite_eq_right hlt]
      have hi32 : i.val = 32 := by scalar_tac
      refine (spec_ok _).mpr ?_
      show out = src
      rw [Array.eq_iff]
      apply List.ext_getElem? fun j => ?_
      by_cases hj : j < 32
      · exact hout j (by omega)
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · exact ⟨by simp, fun j hj => absurd hj (by simp)⟩

/-- `conditional_select` on arrays of 32 bytes: `a` on the choice `0`, `b` on the choice `1`
(the contract of the generic function, at this instance) -/
theorem Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.model_spec
    (a b : Array Std.U8 32#usize) (choice : subtle.Choice) (hc : choice.IsValid) :
    Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.model
        a b choice ⦃ r => (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) ⦄ := by
  unfold Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.model
  rcases hc with rfl | rfl
  · step as ⟨m, hm⟩
    have hm' : m = 0#u8 := by scalar_tac
    subst hm'
    apply WP.spec_mono (arraySelectLoop_spec 0#u8 a b a fun j _ x y hx _ => by
      rw [hx]; congr 1; bv_tac 8)
    rintro r rfl
    exact ⟨rfl, fun h => absurd h (by decide)⟩
  · step as ⟨m, hm⟩
    have hm' : m = 255#u8 := by scalar_tac
    subst hm'
    apply WP.spec_mono (arraySelectLoop_spec 255#u8 a b b fun j _ x y _ hy => by
      rw [hy]; congr 1; bv_tac 8)
    rintro r rfl
    exact ⟨fun h => absurd h (by decide), rfl⟩

theorem subtle.CtOption.new.model_spec {T : Type} (value : T) (is_some : subtle.Choice) :
    subtle.CtOption.new.model value is_some ⦃ opt => opt = { value, is_some } ⦄ := by
  simp [subtle.CtOption.new.model]

/-! ## The assumption: each function is its model -/

/-- The operations of `subtle` are their models: what a correctness theorem of the compiled
program assumes of them (in place of their contracts, which follow). The generic `ct_eq` on
slices and `conditional_select` on arrays are their models at the instances the crate calls
them at. -/
structure subtle.Models : Prop where
  unwrap_u8 : ∀ c, _root_.subtle.Choice.unwrap_u8 c = subtle.Choice.unwrap_u8.model c
  bool_from_choice : ∀ c, _root_.Bool.Insts.CoreConvertFromChoice.from c =
    Bool.Insts.CoreConvertFromChoice.from.model c
  choice_bitand : ∀ a b, _root_.subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand a b =
    subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.model a b
  choice_bitor : ∀ a b, _root_.subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor a b =
    subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.model a b
  choice_not : ∀ c, _root_.subtle.Choice.Insts.CoreOpsBitNotChoice.not c =
    subtle.Choice.Insts.CoreOpsBitNotChoice.not.model c
  choice_from_u8 : ∀ x, _root_.subtle.Choice.Insts.CoreConvertFromU8.from x =
    subtle.Choice.Insts.CoreConvertFromU8.from.model x
  u8_ct_eq : ∀ a b, _root_.U8.Insts.SubtleConstantTimeEq.ct_eq a b =
    U8.Insts.SubtleConstantTimeEq.ct_eq.model a b
  u16_ct_eq : ∀ a b, _root_.U16.Insts.SubtleConstantTimeEq.ct_eq a b =
    U16.Insts.SubtleConstantTimeEq.ct_eq.model a b
  u8_conditional_select : ∀ a b c, _root_.U8.Insts.SubtleConditionallySelectable.conditional_select a b c =
    U8.Insts.SubtleConditionallySelectable.conditional_select.model a b c
  u8_conditional_assign : ∀ a b c, _root_.U8.Insts.SubtleConditionallySelectable.conditional_assign a b c =
    U8.Insts.SubtleConditionallySelectable.conditional_assign.model a b c
  u8_conditional_swap : ∀ a b c, _root_.U8.Insts.SubtleConditionallySelectable.conditional_swap a b c =
    U8.Insts.SubtleConditionallySelectable.conditional_swap.model a b c
  u32_conditional_select : ∀ a b c, _root_.U32.Insts.SubtleConditionallySelectable.conditional_select a b c =
    U32.Insts.SubtleConditionallySelectable.conditional_select.model a b c
  u32_conditional_assign : ∀ a b c, _root_.U32.Insts.SubtleConditionallySelectable.conditional_assign a b c =
    U32.Insts.SubtleConditionallySelectable.conditional_assign.model a b c
  u32_conditional_swap : ∀ a b c, _root_.U32.Insts.SubtleConditionallySelectable.conditional_swap a b c =
    U32.Insts.SubtleConditionallySelectable.conditional_swap.model a b c
  u64_conditional_select : ∀ a b c, _root_.U64.Insts.SubtleConditionallySelectable.conditional_select a b c =
    U64.Insts.SubtleConditionallySelectable.conditional_select.model a b c
  u64_conditional_assign : ∀ a b c, _root_.U64.Insts.SubtleConditionallySelectable.conditional_assign a b c =
    U64.Insts.SubtleConditionallySelectable.conditional_assign.model a b c
  u64_conditional_swap : ∀ a b c, _root_.U64.Insts.SubtleConditionallySelectable.conditional_swap a b c =
    U64.Insts.SubtleConditionallySelectable.conditional_swap.model a b c
  slice_u8_ct_eq : ∀ a b,
    _root_.Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq a b =
      Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.model a b
  array_u8_32_conditional_select : ∀ (a b : Array Std.U8 32#usize) c,
    _root_.Array.Insts.SubtleConditionallySelectable.conditional_select
        U8.Insts.SubtleConditionallySelectable a b c =
      Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.model
        a b c
  ctOption_new : ∀ {T : Type} (value : T) (is_some : subtle.Choice),
    _root_.subtle.CtOption.new value is_some = subtle.CtOption.new.model value is_some

/-! The contracts of the repository, from the models -/

theorem subtle.Models.unwrap_u8_contract (h : subtle.Models) : _root_.subtle.Choice.unwrap_u8.Contract :=
  fun c _ => by rw [h.unwrap_u8]; exact subtle.Choice.unwrap_u8.model_spec c

theorem subtle.Models.bool_from_choice_contract (h : subtle.Models) :
    _root_.Bool.Insts.CoreConvertFromChoice.from.Contract :=
  fun c _ => by rw [h.bool_from_choice]; exact Bool.Insts.CoreConvertFromChoice.from.model_spec c

theorem subtle.Models.choice_bitand_contract (h : subtle.Models) :
    _root_.subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.Contract :=
  fun a b ha hb => by
    rw [h.choice_bitand]; exact subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.model_spec a b ha hb

theorem subtle.Models.choice_bitor_contract (h : subtle.Models) :
    _root_.subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.Contract :=
  fun a b ha hb => by
    rw [h.choice_bitor]; exact subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.model_spec a b ha hb

theorem subtle.Models.choice_not_contract (h : subtle.Models) :
    _root_.subtle.Choice.Insts.CoreOpsBitNotChoice.not.Contract :=
  fun c hc => by rw [h.choice_not]; exact subtle.Choice.Insts.CoreOpsBitNotChoice.not.model_spec c hc

theorem subtle.Models.choice_from_u8_contract (h : subtle.Models) :
    _root_.subtle.Choice.Insts.CoreConvertFromU8.from.Contract :=
  fun x hx => by rw [h.choice_from_u8]; exact subtle.Choice.Insts.CoreConvertFromU8.from.model_spec x hx

theorem subtle.Models.u8_ct_eq_contract (h : subtle.Models) :
    _root_.U8.Insts.SubtleConstantTimeEq.ct_eq.Contract :=
  fun a b => by rw [h.u8_ct_eq]; exact ctEqModel_spec .U8 a b

theorem subtle.Models.u16_ct_eq_contract (h : subtle.Models) :
    _root_.U16.Insts.SubtleConstantTimeEq.ct_eq.Contract :=
  fun a b => by rw [h.u16_ct_eq]; exact ctEqModel_spec .U16 a b

theorem subtle.Models.u8_conditional_select_contract (h : subtle.Models) :
    _root_.U8.Insts.SubtleConditionallySelectable.conditional_select.Contract :=
  fun a b c hc => by rw [h.u8_conditional_select]; exact selectModel_spec_u8 a b c hc

theorem subtle.Models.u8_conditional_assign_contract (h : subtle.Models) :
    _root_.U8.Insts.SubtleConditionallySelectable.conditional_assign.Contract :=
  fun a b c hc => by rw [h.u8_conditional_assign]; exact selectModel_spec_u8 a b c hc

theorem subtle.Models.u32_conditional_select_contract (h : subtle.Models) :
    _root_.U32.Insts.SubtleConditionallySelectable.conditional_select.Contract :=
  fun a b c hc => by rw [h.u32_conditional_select]; exact selectModel_spec_u32 a b c hc

theorem subtle.Models.u32_conditional_assign_contract (h : subtle.Models) :
    _root_.U32.Insts.SubtleConditionallySelectable.conditional_assign.Contract :=
  fun a b c hc => by rw [h.u32_conditional_assign]; exact selectModel_spec_u32 a b c hc

theorem subtle.Models.u32_conditional_swap_contract (h : subtle.Models) :
    _root_.U32.Insts.SubtleConditionallySelectable.conditional_swap.Contract :=
  fun a b c hc => by rw [h.u32_conditional_swap]; exact swapModel_spec_u32 a b c hc

theorem subtle.Models.u64_conditional_select_contract (h : subtle.Models) :
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_select.Contract :=
  fun a b c hc => by rw [h.u64_conditional_select]; exact selectModel_spec_u64 a b c hc

theorem subtle.Models.u64_conditional_assign_contract (h : subtle.Models) :
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_assign.Contract :=
  fun a b c hc => by rw [h.u64_conditional_assign]; exact selectModel_spec_u64 a b c hc

theorem subtle.Models.u64_conditional_swap_contract (h : subtle.Models) :
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_swap.Contract :=
  fun a b c hc => by rw [h.u64_conditional_swap]; exact swapModel_spec_u64 a b c hc

/-- The contract of `ct_eq` on slices, at the instance of `u8` -/
theorem subtle.Models.slice_u8_ct_eq_spec (h : subtle.Models) (a b : Slice Std.U8) :
    _root_.Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq a b ⦃ c =>
      c.IsValid ∧ (a = b → c = 1#u8) ∧ (a ≠ b → c = 0#u8) ⦄ := by
  rw [h.slice_u8_ct_eq]
  exact Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.model_spec a b

/-- The contract of `conditional_select` on arrays, at the instance of `u8` and the length 32 -/
theorem subtle.Models.array_u8_32_conditional_select_spec (h : subtle.Models)
    (a b : Array Std.U8 32#usize) (choice : subtle.Choice) (hc : choice.IsValid) :
    _root_.Array.Insts.SubtleConditionallySelectable.conditional_select
        U8.Insts.SubtleConditionallySelectable a b choice ⦃ r =>
      (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) ⦄ := by
  rw [h.array_u8_32_conditional_select]
  exact Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.model_spec
    a b choice hc

theorem subtle.Models.ctOption_new_contract (h : subtle.Models) : _root_.subtle.CtOption.new.Contract :=
  fun value is_some _ => by rw [h.ctOption_new]; exact subtle.CtOption.new.model_spec value is_some


/-! ## The denotation theorems of the models, under the assumption

The crate theorem in L (`#deep_l_theorem`) needs, for each function whose body is a model, that
its deep term denotes the function of the table (the opaque constant): from `subtle.Models`
(the function is its model) and the theorem of the model (`model_eq`). `CtOption::new` is
called at `Scalar` only (`Scalar::from_canonical_bytes`): its instance there is given as a
closed term (`deep_scalar`), the crate theorem taking the instances of generic functions as
closed definitions. -/

theorem subtle.Choice.unwrap_u8.deep_eq (h : subtle.Models) (c : subtle.Choice) :
    _root_.subtle.Choice.unwrap_u8 c = subtle.Choice.unwrap_u8.deep.denote (c ::ₑ .nil) := by
  rw [h.unwrap_u8]; exact subtle.Choice.unwrap_u8.model_eq c

theorem Bool.Insts.CoreConvertFromChoice.from.deep_eq (h : subtle.Models) (c : subtle.Choice) :
    _root_.Bool.Insts.CoreConvertFromChoice.from c = Bool.Insts.CoreConvertFromChoice.from.deep.denote (c ::ₑ .nil) := by
  rw [h.bool_from_choice]; exact Bool.Insts.CoreConvertFromChoice.from.model_eq c

theorem subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.deep_eq (h : subtle.Models) (a : subtle.Choice) (b : subtle.Choice) :
    _root_.subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand a b = subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.deep.denote (a ::ₑ b ::ₑ .nil) := by
  rw [h.choice_bitand]; exact subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.model_eq a b

theorem subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.deep_eq (h : subtle.Models) (a : subtle.Choice) (b : subtle.Choice) :
    _root_.subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor a b = subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.deep.denote (a ::ₑ b ::ₑ .nil) := by
  rw [h.choice_bitor]; exact subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.model_eq a b

theorem subtle.Choice.Insts.CoreOpsBitNotChoice.not.deep_eq (h : subtle.Models) (c : subtle.Choice) :
    _root_.subtle.Choice.Insts.CoreOpsBitNotChoice.not c = subtle.Choice.Insts.CoreOpsBitNotChoice.not.deep.denote (c ::ₑ .nil) := by
  rw [h.choice_not]; exact subtle.Choice.Insts.CoreOpsBitNotChoice.not.model_eq c

theorem subtle.Choice.Insts.CoreConvertFromU8.from.deep_eq (h : subtle.Models) (x : Std.U8) :
    _root_.subtle.Choice.Insts.CoreConvertFromU8.from x = subtle.Choice.Insts.CoreConvertFromU8.from.deep.denote (x ::ₑ .nil) := by
  rw [h.choice_from_u8]; exact subtle.Choice.Insts.CoreConvertFromU8.from.model_eq x

theorem U8.Insts.SubtleConstantTimeEq.ct_eq.deep_eq (h : subtle.Models) (a : Std.U8) (b : Std.U8) :
    _root_.U8.Insts.SubtleConstantTimeEq.ct_eq a b = U8.Insts.SubtleConstantTimeEq.ct_eq.deep.denote (a ::ₑ b ::ₑ .nil) := by
  rw [h.u8_ct_eq]; exact ctEqModel_eq .U8 a b

theorem U16.Insts.SubtleConstantTimeEq.ct_eq.deep_eq (h : subtle.Models) (a : Std.U16) (b : Std.U16) :
    _root_.U16.Insts.SubtleConstantTimeEq.ct_eq a b = U16.Insts.SubtleConstantTimeEq.ct_eq.deep.denote (a ::ₑ b ::ₑ .nil) := by
  rw [h.u16_ct_eq]; exact ctEqModel_eq .U16 a b

theorem U8.Insts.SubtleConditionallySelectable.conditional_select.deep_eq (h : subtle.Models) (a : Std.U8) (b : Std.U8) (c : subtle.Choice) :
    _root_.U8.Insts.SubtleConditionallySelectable.conditional_select a b c = U8.Insts.SubtleConditionallySelectable.conditional_select.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.u8_conditional_select]; exact selectModel_eq .U8 255 (by decide) a b c

theorem U8.Insts.SubtleConditionallySelectable.conditional_assign.deep_eq (h : subtle.Models) (a : Std.U8) (b : Std.U8) (c : subtle.Choice) :
    _root_.U8.Insts.SubtleConditionallySelectable.conditional_assign a b c = U8.Insts.SubtleConditionallySelectable.conditional_assign.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.u8_conditional_assign]; exact selectModel_eq .U8 255 (by decide) a b c

theorem U8.Insts.SubtleConditionallySelectable.conditional_swap.deep_eq (h : subtle.Models) (a : Std.U8) (b : Std.U8) (c : subtle.Choice) :
    _root_.U8.Insts.SubtleConditionallySelectable.conditional_swap a b c = U8.Insts.SubtleConditionallySelectable.conditional_swap.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.u8_conditional_swap]; exact swapModel_eq .U8 255 (by decide) a b c

theorem U32.Insts.SubtleConditionallySelectable.conditional_select.deep_eq (h : subtle.Models) (a : Std.U32) (b : Std.U32) (c : subtle.Choice) :
    _root_.U32.Insts.SubtleConditionallySelectable.conditional_select a b c = U32.Insts.SubtleConditionallySelectable.conditional_select.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.u32_conditional_select]; exact selectModel_eq .U32 4294967295 (by decide) a b c

theorem U32.Insts.SubtleConditionallySelectable.conditional_assign.deep_eq (h : subtle.Models) (a : Std.U32) (b : Std.U32) (c : subtle.Choice) :
    _root_.U32.Insts.SubtleConditionallySelectable.conditional_assign a b c = U32.Insts.SubtleConditionallySelectable.conditional_assign.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.u32_conditional_assign]; exact selectModel_eq .U32 4294967295 (by decide) a b c

theorem U32.Insts.SubtleConditionallySelectable.conditional_swap.deep_eq (h : subtle.Models) (a : Std.U32) (b : Std.U32) (c : subtle.Choice) :
    _root_.U32.Insts.SubtleConditionallySelectable.conditional_swap a b c = U32.Insts.SubtleConditionallySelectable.conditional_swap.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.u32_conditional_swap]; exact swapModel_eq .U32 4294967295 (by decide) a b c

theorem U64.Insts.SubtleConditionallySelectable.conditional_select.deep_eq (h : subtle.Models) (a : Std.U64) (b : Std.U64) (c : subtle.Choice) :
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_select a b c = U64.Insts.SubtleConditionallySelectable.conditional_select.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.u64_conditional_select]; exact selectModel_eq .U64 18446744073709551615 (by decide) a b c

theorem U64.Insts.SubtleConditionallySelectable.conditional_assign.deep_eq (h : subtle.Models) (a : Std.U64) (b : Std.U64) (c : subtle.Choice) :
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_assign a b c = U64.Insts.SubtleConditionallySelectable.conditional_assign.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.u64_conditional_assign]; exact selectModel_eq .U64 18446744073709551615 (by decide) a b c

theorem U64.Insts.SubtleConditionallySelectable.conditional_swap.deep_eq (h : subtle.Models) (a : Std.U64) (b : Std.U64) (c : subtle.Choice) :
    _root_.U64.Insts.SubtleConditionallySelectable.conditional_swap a b c = U64.Insts.SubtleConditionallySelectable.conditional_swap.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.u64_conditional_swap]; exact swapModel_eq .U64 18446744073709551615 (by decide) a b c

theorem Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.deep_eq (h : subtle.Models) (a : Slice Std.U8) (b : Slice Std.U8) :
    _root_.Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq a b = Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.deep.denote (a ::ₑ b ::ₑ .nil) := by
  rw [h.slice_u8_ct_eq]; exact Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.model_eq a b

theorem Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.deep_eq (h : subtle.Models) (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) (c : subtle.Choice) :
    _root_.Array.Insts.SubtleConditionallySelectable.conditional_select U8.Insts.SubtleConditionallySelectable a b c = Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.deep.denote (a ::ₑ b ::ₑ c ::ₑ .nil) := by
  rw [h.array_u8_32_conditional_select]; exact Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.model_eq a b c

local notation "ScalarT" => Ty.adt (TypeRef.crate TypeName.scalar_Scalar) [] []

/-- `CtOption::new` at `Scalar` -/
def subtle.CtOption.new.deep_scalar :
    DeepExpr ⟨[], []⟩ [ScalarT, TypeName.subtle_Choice.ty]
      (.result (.adt (.crate TypeName.subtle_CtOption) [ScalarT] [])) :=
  .ok (.ctor (.crate TypeName.subtle_CtOption) 0 [ScalarT] [] [ScalarT, TypeName.subtle_Choice.ty] rfl
    (.cons x0 (.cons x1 .nil)))

theorem subtle.CtOption.new.deep_scalar_eq (h : subtle.Models) (value : scalar.Scalar) (is_some : subtle.Choice) :
    _root_.subtle.CtOption.new value is_some =
      subtle.CtOption.new.deep_scalar.denote (value ::ₑ is_some ::ₑ .nil) := by
  rw [h.ctOption_new]; deep_rfl

/-! ## The models have the signatures of the functions

The deep term of a model is the body of the function of the closed world of the same name: its
context and its type are the inputs and the output of the entry of the table (`Choice` being
`u8`, the descriptor of its Lean model). -/

/-- The signature of a deep term -/
def sigOf {σ : TyEnv} {Γ : List (Ty TypeName)} {τ : Ty TypeName} (_ : DeepExpr σ Γ τ) : Sig TypeName := ⟨Γ, τ⟩

example : FunNames.sig (N := TypeName) FunName.subtle_Choice_unwrap_u8 = sigOf subtle.Choice.unwrap_u8.deep := rfl
example : FunNames.sig (N := TypeName) FunName.Bool_Insts_CoreConvertFromChoice_from = sigOf Bool.Insts.CoreConvertFromChoice.from.deep := rfl
example : FunNames.sig (N := TypeName) FunName.subtle_Choice_Insts_CoreOpsBitBitAndChoiceChoice_bitand = sigOf subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand.deep := rfl
example : FunNames.sig (N := TypeName) FunName.subtle_Choice_Insts_CoreOpsBitBitOrChoiceChoice_bitor = sigOf subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor.deep := rfl
example : FunNames.sig (N := TypeName) FunName.subtle_Choice_Insts_CoreOpsBitNotChoice_not = sigOf subtle.Choice.Insts.CoreOpsBitNotChoice.not.deep := rfl
example : FunNames.sig (N := TypeName) FunName.subtle_Choice_Insts_CoreConvertFromU8_from = sigOf subtle.Choice.Insts.CoreConvertFromU8.from.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U8_Insts_SubtleConstantTimeEq_ct_eq = sigOf U8.Insts.SubtleConstantTimeEq.ct_eq.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U16_Insts_SubtleConstantTimeEq_ct_eq = sigOf U16.Insts.SubtleConstantTimeEq.ct_eq.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U8_Insts_SubtleConditionallySelectable_conditional_select = sigOf U8.Insts.SubtleConditionallySelectable.conditional_select.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U8_Insts_SubtleConditionallySelectable_conditional_assign = sigOf U8.Insts.SubtleConditionallySelectable.conditional_assign.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U8_Insts_SubtleConditionallySelectable_conditional_swap = sigOf U8.Insts.SubtleConditionallySelectable.conditional_swap.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U32_Insts_SubtleConditionallySelectable_conditional_select = sigOf U32.Insts.SubtleConditionallySelectable.conditional_select.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U32_Insts_SubtleConditionallySelectable_conditional_assign = sigOf U32.Insts.SubtleConditionallySelectable.conditional_assign.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U32_Insts_SubtleConditionallySelectable_conditional_swap = sigOf U32.Insts.SubtleConditionallySelectable.conditional_swap.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U64_Insts_SubtleConditionallySelectable_conditional_select = sigOf U64.Insts.SubtleConditionallySelectable.conditional_select.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U64_Insts_SubtleConditionallySelectable_conditional_assign = sigOf U64.Insts.SubtleConditionallySelectable.conditional_assign.deep := rfl
example : FunNames.sig (N := TypeName) FunName.U64_Insts_SubtleConditionallySelectable_conditional_swap = sigOf U64.Insts.SubtleConditionallySelectable.conditional_swap.deep := rfl
example : FunNames.sig (N := TypeName) FunName.Slice_Insts_SubtleConstantTimeEq_ct_eq__u8__U8_Insts_SubtleConstantTimeEq = sigOf Slice.Insts.SubtleConstantTimeEq.ct_eq__u8__U8_Insts_SubtleConstantTimeEq.deep := rfl
example : FunNames.sig (N := TypeName) FunName.Array_Insts_SubtleConditionallySelectable_conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable = sigOf Array.Insts.SubtleConditionallySelectable.conditional_select__u8_32__U8_Insts_SubtleConditionallySelectable.deep := rfl
example : FunNames.sig (N := TypeName) FunName.subtle_CtOption_new = sigOf (subtle.CtOption.new.deep (T := Nat)) := rfl

end Curve25519Dalek
