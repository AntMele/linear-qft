import UnitaryQFT.Synthesis.Addresses

/-! Every nonzero monomial has a phase which is a fourth root of unity.
The two tests require no continuously varying angles. -/
noncomputable section
namespace UnitaryQFT.Correction
open LinearQFT LinearQFT.Circuit Finset Taylor Complex
open scoped Real

variable {q r d : ℕ}

private def Axial (z : ℂ) : Prop := ∃ a : ℝ, z = a ∨ z = a * I

private theorem Axial.mul {z w : ℂ} (hz : Axial z) (hw : Axial w) : Axial (z*w) := by
  obtain ⟨a,ha|ha⟩ := hz <;> obtain ⟨b,hb|hb⟩ := hw <;> rw [ha,hb]
  · exact ⟨a*b,.inl (by simp)⟩
  · exact ⟨a*b,.inr (by simp [mul_assoc])⟩
  · exact ⟨a*b,.inr (by push_cast; ring)⟩
  · refine ⟨-(a*b),.inl ?_⟩
    rw [mul_mul_mul_comm,I_mul_I]
    simp

private theorem axial_weight {P : ℕ} {D : Type} (T : ShiftTests P D)
    (ht : ∀ i, ∃ t : ℝ, T.coeff i = t * I) (j : Sequence D d) :
    Axial (weight T d j) := by
  refine Axial.mul ⟨7/8 * (↑j.1.val.factorial : ℝ)⁻¹,.inl (by push_cast; rfl)⟩ ?_
  change Axial (∏ i, T.coeff (j.2 i))
  generalize (univ : Finset (Fin j.1.val)) = s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,.inl (by simp)⟩
  | @insert a s ha ih =>
    rw [prod_insert ha]
    refine Axial.mul ?_ ih
    obtain ⟨t,he⟩ := ht (j.2 a)
    exact ⟨t,.inr he⟩

private theorem unit_axis {z : ℂ} (hz : Axial z) :
    unitPart z = 1 ∨ unitPart z = -1 ∨ unitPart z = I ∨ unitPart z = -I := by
  by_cases h : z = 0
  · exact .inl (by simp [unitPart,h])
  obtain ⟨a,ha|ha⟩ := hz
  · have he : a ≠ 0 := by intro he; simp [he,ha] at h
    rw [unitPart,if_neg h,ha,norm_real,Real.norm_eq_abs]
    rcases lt_or_gt_of_ne he with hn|hp
    · exact .inr (.inl (by rw [abs_of_neg hn,ofReal_neg,div_neg,div_self (ofReal_ne_zero.mpr he)]))
    · exact .inl (by rw [abs_of_pos hp,div_self (ofReal_ne_zero.mpr he)])
  · have he : a ≠ 0 := by intro he; simp [he,ha] at h
    rw [unitPart,if_neg h,ha,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    have hn' := ofReal_ne_zero.mpr he
    rcases lt_or_gt_of_ne he with hn|hp
    · exact .inr (.inr (.inr (by rw [abs_of_neg hn,ofReal_neg,div_neg,mul_div_cancel_left₀ _ hn'])))
    · exact .inr (.inr (.inl (by rw [abs_of_pos hp,mul_div_cancel_left₀ _ hn'])))

theorem weight_phase_of_imaginary {P : ℕ} {D : Type} (T : ShiftTests P D)
    (ht : ∀ i, ∃ t : ℝ, T.coeff i = t * I) (j : Sequence D d) :
    ∃ a b : Bool, unitPart (weight T d j) =
      (if a then -1 else 1) * (if b then I else 1) := by
  rcases unit_axis (axial_weight T ht j) with h|h|h|h
  · exact ⟨false,false,by simp [h]⟩
  · exact ⟨true,false,by simp [h]⟩
  · exact ⟨false,true,by simp [h]⟩
  · exact ⟨true,true,by simp [h]⟩

theorem weight_phase (j : Sequence (ResidualIndex q r) d) :
    ∃ a b : Bool, unitPart (weight (residualTests q r) d j) =
      (if a then -1 else 1) * (if b then I else 1) := by
  apply weight_phase_of_imaginary
  intro i
  simp only [residualTests]
  split
  · exact ⟨-(2*π)*scale i.2,by push_cast; ring⟩
  · exact ⟨(2*π)*scale i.2,by push_cast; ring⟩

end UnitaryQFT.Correction
