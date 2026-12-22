import HexagonV2.Checks.Threshold

/-!
# Counting the outcomes of a coherent comparison

Group the squared amplitudes by the disagreement bits. The probability
mass of one transcript factors because the probe amplitudes do.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

variable {A : Type} [Fintype A] [DecidableEq A] [DecidableEq J]

def reports (a w : J → A) : J → Bool := fun j => decide (w j ≠ a j)

theorem one_bit (v : Ket A) (hv : len v = 1) (a : A) (u : Bool) :
    (∑ w, if decide (w ≠ a) = u then ‖v w‖^2 else 0) = probability (‖v a‖^2) u := by
  cases u
  · simp [probability]
  · have hs : ∑ w, ‖v w‖^2 = (1:ℝ) := by rw [← len_sq,hv,one_pow]
    have h : (∑ w, if w ≠ a then ‖v w‖^2 else 0) +
        (∑ w, if w = a then ‖v w‖^2 else 0) = (1:ℝ) := by
      rw [← sum_add_distrib,← hs]
      apply sum_congr rfl
      intro w _
      by_cases he : w = a <;> simp [he]
    simpa [probability] using eq_sub_of_add_eq h

theorem transcript_mass (v : J → Ket A) (hv : ∀ j, len (v j) = 1) (a : J → A)
    (u : J → Bool) :
    (∑ w, if reports a w = u then ‖bundle v w‖^2 else 0) =
      law (fun j => ‖v j (a j)‖^2) u := by
  unfold law
  simp_rw [← one_bit _ (hv _) _ _]
  rw [Fintype.prod_sum (fun (j : J) (w : A) =>
      if decide (w ≠ a j) = u j then ‖v j w‖^2 else 0)]
  apply sum_congr rfl
  intro w _
  simp only [Fintype.prod_ite_zero,bundle,norm_prod,prod_pow,reports,funext_iff]

theorem accept_mass (t : ℕ) (v : J → Ket A) (hv : ∀ j, len (v j) = 1) (a : J → A) :
    (∑ w, if count (reports a w) ≤ t then ‖bundle v w‖^2 else 0) =
      threshold t (fun j => ‖v j (a j)‖^2) := by
  unfold threshold
  simp_rw [← transcript_mass v hv a]
  have expand (u : J → Bool) :
      (if count u ≤ t then (∑ w, if reports a w = u then ‖bundle v w‖^2 else 0) else 0) =
      ∑ w, if reports a w = u then (if count u ≤ t then ‖bundle v w‖^2 else 0) else 0 := by
    by_cases h : count u ≤ t <;> simp [h]
  simp_rw [expand]
  rw [sum_comm]
  simp

end HexagonV2.Checks
