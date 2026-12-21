import UnitaryQFT.Encoding.Verified

/-! Flipping one mask bit in the skew matrix toggles only the row
assigned to it, provided its encoder row vanishes on the selected set. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
open scoped symmDiff

variable {J O Ω : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] [Fintype Ω]

omit [Fintype J] [Fintype Ω] in
theorem toggle_of_single {R : Finset J} {p : Ω → Finset J}
    (h : ∀ i ∈ R, ∃ e : Ω ≃ Ω, ∀ w, p (e w) = {i} ∆ p w) : Toggle R p := by
  intro T hT
  induction T using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by intro w; ext j; simp [mem_symmDiff]⟩
  | @insert i T hi ih =>
    obtain ⟨a,ha⟩ := h i (hT (mem_insert_self _ _))
    obtain ⟨b,hb⟩ := ih (subset_trans (subset_insert _ _) hT)
    refine ⟨b.trans a, fun w => ?_⟩
    rw [Equiv.trans_apply,ha,hb,← symmDiff_assoc]
    have he : ({i}:Finset J) ∆ T = insert i T := by
      ext j
      by_cases hj : j = i
      · subst j; simp [mem_symmDiff,hi]
      · simp [mem_symmDiff,hj]
    rw [he]

omit [Fintype O] in
def flip (o : O) : (O → Bool) ≃ (O → Bool) where
  toFun w j := if j = o then !w j else w j
  invFun w j := if j = o then !w j else w j
  left_inv w := by ext j; by_cases h : j = o <;> simp [h]
  right_inv w := by ext j; by_cases h : j = o <;> simp [h]

omit [DecidableEq J] in
theorem random_eval (C P : Matrix O J ℤ) (w : O → Bool) (x : J → ℤ) (j : J) :
    (randomMap C P w *ᵥ x) j =
      ∑ i, P i j * ((if w i then (1:ℤ) else 0) * (C *ᵥ x) i) := by
  rw [randomMap, ← mulVec_mulVec, ← mulVec_mulVec]
  simp [mulVec, dotProduct, diagonal_apply, ite_mul]

omit [DecidableEq J] in
theorem random_flip (C P : Matrix O J ℤ) (w : O → Bool) (x : J → ℤ) (j : J) (o : O) :
    (randomMap C P (flip o w) *ᵥ x) j = (randomMap C P w *ᵥ x) j +
      (if w o then (-1:ℤ) else 1) * (P o j * (C *ᵥ x) o) := by
  rw [random_eval,random_eval,← sum_erase_add _ _ (mem_univ o),← sum_erase_add _ (fun i =>
    P i j * ((if w i then (1:ℤ) else 0) * (C *ᵥ x) i)) (mem_univ o),add_assoc]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp [flip,(mem_erase.mp hi).1]
  · cases h : w o <;> simp [flip,h]

theorem toggle_skew {C : Matrix O J ℤ} {p : O → J}
    {rows : Finset J → Finset J} {S : Finset J}
    (h : ∀ i ∈ rows S, ∃ o, p o = i ∧ ¬(2:ℤ) ∣ (C *ᵥ plane 0 S) o ∧
      ∀ j ∈ rows S, C o j = 0) : Toggle (rows S) (marked C (repeatRows p) rows S) := by
  apply toggle_of_single
  intro i hi
  obtain ⟨o,ho,hodd,hc⟩ := h i hi
  refine ⟨flip o,fun w => ?_⟩
  ext j
  by_cases hj : j ∈ rows S
  · simp only [marked,mem_inter,mem_symmDiff,mem_singleton,mem_filter,supp,mem_univ,
      true_and,hj,and_true,transpose_sub,random_transpose,sub_mulVec,Pi.sub_apply,pow_one,
      random_flip,hc j hj,zero_mul,mul_zero,add_zero]
    by_cases hji : j = i
    · subst j
      cases hw : w o <;> simp [repeatRows,ho] <;> omega
    · simp [repeatRows,ho,hji,Ne.symm hji]
  · have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
    simp [marked,mem_symmDiff,hj,hji]

end UnitaryQFT.Encoding
