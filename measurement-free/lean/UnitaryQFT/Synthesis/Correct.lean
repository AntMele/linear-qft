import UnitaryQFT.Synthesis.Selectors

/-! Charge once for the call to the two layers, twice for the retained
diagonals, and separately for the two controlled tests. -/
noncomputable section
namespace UnitaryQFT.Correction
open Matrix LinearQFT LinearQFT.Circuit Finset Shifts
open scoped Matrix.Norms.L2Operator

variable {P g a b c l : ℕ} {R Φ : Angle P} {δ : ℝ}

/-- The two controlled circuits depend only on the omitted phases, never
on the call between them. The work bound includes the common index. -/
def Tests (R : Angle P) (c l : ℕ) : Prop :=
  ∃ t ≤ c, ∃ pre post : Selector P t,
    Compiles (run pre) c ∧ Compiles (run post) c ∧
    ∀ i y x, ‖kernel pre post i y x - correction R i y x‖ ≤ 1 / (2:ℝ)^(P+l)

theorem implement {A : Sq (Word P)} (ha : ‖A‖ ≤ 1)
    (ht : Tests R c l)
    (hu : ApproxBlock (multiplex (Taylor.localPart Φ A)) g δ) :
    ApproxBlock ((7/8:ℂ) • shiftAverage Φ R A) (g+3*c+6*P) (δ+1/(2:ℝ)^l) := by
  obtain ⟨t,ht,pre,post,hp,hq,hk⟩ := ht
  let F := Taylor.localPart Φ A
  obtain ⟨V,hv,he⟩ := hu.left (Word t)
  have h : ApproxBlock (multiplex (act pre post F)) (c+g+c+t) δ := by
    have hh : ApproxBlock (run post * onLeft (multiplex F) (Word t) * run pre)
        (c+g+c) δ := by
      refine ⟨_,(hq.mul hv).mul hp,?_⟩
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp.contract).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hq.contract).trans he)))
    have hh' := hh.hide
    rwa [width_word, zeros_word, sandwich] at hh'
  obtain ⟨U,hU,herr⟩ := average_approx h
  refine ⟨U,hU.mono (by omega),?_⟩
  rw [← corrected_sum]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add herr (weighted_error (shifts_len P) ?_))
  intro i
  rw [← correction_eq, act]
  have eq : Taylor.applyEntries (kernel pre post i) (F i) -
      Taylor.applyEntries (correction R i) (F i) =
      Taylor.applyEntries (kernel pre post i - correction R i) (F i) := by
    ext y x
    simp [Taylor.applyEntries,sub_mul]
  change ‖Taylor.applyEntries _ (F i) - Taylor.applyEntries _ (F i)‖ ≤ _
  rw [eq]
  refine (entry_bound (M := kernel pre post i - correction R i)
    (hk i) (Taylor.localPart_norm Φ ha i)).trans ?_
  rw [pow_add]
  field_simp
  exact le_rfl

end UnitaryQFT.Correction
