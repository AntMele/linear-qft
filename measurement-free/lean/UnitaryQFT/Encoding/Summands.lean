import UnitaryQFT.Encoding.Readback

/-! A single width-s arithmetic circuit suffices for every summand.
An absent extra shift is encoded by zero, and shorter words by padding
their low bits with zeros. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 1024

variable {I J O K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] {s k j : ℕ}

omit [Fintype K] [DecidableEq K] in
theorem align_full (x : V K s) : align s x = x := by
  funext i
  simp [align,scaled]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem extra_words (s : ℕ) (E : Matrix K J ℤ) (a : Args I J) (z : V K k) :
    extra s E a z =
      (((reduce s a.X,reduce s a.Y),
        (reduce s a.U,reduce s a.Z + applyWords Eᵀ (align s z))),
        (align s z,reduce s (-(E *ᵥ a.U)))) := by
  simp only [extra,words,encShift,reduce_add,← mulVec_smul,apply_reduce,align_reduce]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem extra_aligned (s : ℕ) (E : Matrix K J ℤ) (a : Args I J) (z : V K k) :
    extra s E a (align s z) = extra s E a z := by
  rw [extra_words,extra_words,align_full]

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem extra_zero (E : Matrix K J ℤ) (a : Args I J) (f : Pair s → ℂ)
    (hf : ∀ y, f (0,y) = 1) :
    localProduct f (extra s E a (0 : V K s)) = Batch.residual f a := by
  have hz : applyWords (s := s) Eᵀ 0 = 0 := by
    funext j
    simp [applyWords]
  rw [extra_words,align_full,hz,add_zero,localProduct,Batch.residual,factors,
    Fintype.prod_sum_type]
  simp only [productOn,Pi.zero_apply,hf,prod_const_one,mul_one]
  rfl

omit [DecidableEq I] in
/-- This is the functional used in the operator-norm bound, written
entirely in terms of values on the physical output registers. The signed
weights and the distribution of shifts are still mathematical averages. -/
theorem implemented_outputs (G H : Matrix J I ℤ) (C P : Matrix O J ℤ)
    (E : Matrix K J ℤ) (w : O → Bool) (x : Input I s)
    (rows : Finset J → Finset J) (t : ℕ) (f : Pair s → ℂ) (hf : ∀ y, f (0,y) = 1) :
    let M := randomMap C P w
    let L := M - Mᵀ
    let ev := fun (r : V J s) (z : V K s) =>
      localProduct f (selected G H C P E (((x,r),w),z))
    implemented t G H L E rows (reps x.1) (reps x.2) f (Batch.residual f) =
      (∑ r : V J s, (ev r 0 - ∑ j ∈ range s, ∑ S ∈ masks L rows t,
        test (j+1) t (E *ᵥ plane j S) (fun z => ev r (align s z)))) /
        ((2:ℂ)^s)^Fintype.card J := by
  dsimp only
  simp only [implemented,avg_apply,LinearMap.sub_apply,LinearMap.proj_apply,
    LinearMap.sum_apply,selected,extra_zero _ _ _ hf,extra_aligned,extra_product,shiftedArgs]
  rfl

/-- A single call to the product block between computation and
uncomputation gives every contribution required by the signed sum.
The total cost includes the additional output words and their reversal. -/
theorem implemented_readback {B : Type} [Reg B] [Fintype B] [DecidableEq B]
    {g a b : ℕ} (G H : Matrix J I ℤ) (C P : Matrix O J ℤ)
    (E : Matrix K J ℤ) (w : O → Bool) (x : Input I s)
    (rows : Finset J → Finset J) (t : ℕ) (f : Pair s → ℂ) (hf : ∀ y, f (0,y) = 1)
    (U : Sq (Outputs I J K s × B))
    (hu : ∀ y, zeroBlock (init (Outputs I J K s) (zeros B)) U y y = localProduct f y)
    (hU : Gates 3 U g a)
    (hS : Gates 3 (move (write (selected (s := s) (k := s) G H C P E))) b b) :
    let M := randomMap C P w
    let L := M - Mᵀ
    let W := readback (selected (s := s) (k := s) G H C P E) U
    let Z := zeroBlock (init (RandomSource I J O K s s) (zeros (Outputs I J K s),zeros B)) W
    let ev := fun (r : V J s) (z : V K s) => Z (((x,r),w),z) (((x,r),w),z)
    Gates 3 W (b+g+b) (max b a) ∧
    implemented t G H L E rows (reps x.1) (reps x.2) f (Batch.residual f) =
      (∑ r : V J s, (ev r 0 - ∑ j ∈ range s, ∑ S ∈ masks L rows t,
        test (j+1) t (E *ᵥ plane j S) (fun z => ev r (align s z)))) /
        ((2:ℂ)^s)^Fintype.card J := by
  refine ⟨readback_cost hS hU,?_⟩
  simp only [readback_block,hu,Matrix.diagonal_apply_eq]
  exact implemented_outputs G H C P E w x rows t f hf

end UnitaryQFT.Encoding
