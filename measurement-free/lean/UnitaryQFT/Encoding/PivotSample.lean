import UnitaryQFT.Encoding.Rows

/-! Generating the prescribed row pattern. Partitioning the uniform
sum according to the original pattern accounts for the multiplicity
of every output, even when the summand depends on the entire string. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
open scoped symmDiff

variable {J Ω : Type} [DecidableEq J] [Fintype Ω] {R : Finset J} {p : Ω → Finset J}

omit [Fintype Ω] in
theorem toggles (h : Toggle R p) :
    ∃ e : Finset J → (Ω ≃ Ω), ∀ T ⊆ R, ∀ w, p (e T w) = T ∆ p w := by
  classical
  have hh (T : Finset J) : ∃ a : Ω ≃ Ω, T ⊆ R → ∀ w, p (a w) = T ∆ p w := by
    by_cases ht : T ⊆ R
    · obtain ⟨a,ha⟩ := h T ht
      exact ⟨a,fun _ => ha⟩
    · exact ⟨Equiv.refl _,fun hh => (ht hh).elim⟩
  exact Classical.skolem.mp hh

omit [Fintype Ω] in
theorem delta_subset {T U : Finset J} (hT : T ⊆ R) (hU : U ⊆ R) : T ∆ U ⊆ R := by
  intro i hi
  rcases mem_symmDiff.mp hi with h|h
  · exact hT h.1
  · exact hU h.1

theorem pivot_sum_exact (hp : ∀ w, p w ⊆ R)
    {e : Finset J → (Ω ≃ Ω)} (he : ∀ T ⊆ R, ∀ w, p (e T w) = T ∆ p w)
    (T : Finset J) (hT : T ⊆ R) (F : Ω → ℂ) :
    (∑ w, F (e (T ∆ p w) w)) = 2^R.card * ∑ w with p w = T, F w := by
  classical
  have ha (U : Finset J) (hU : U ∈ R.powerset) :
      ∑ w, (if p w = U then F (e (T ∆ U) w) else 0) = ∑ w with p w = T, F w := by
    let a := e (T ∆ U)
    have hiff (w : Ω) : p (a w) = T ↔ p w = U := by
      rw [show p (a w) = _ from he _ (delta_subset hT (mem_powerset.mp hU)) w]
      constructor
      · intro h
        have h' := congrArg (fun V => (T ∆ U) ∆ V) h
        simpa using h'
      · intro h
        rw [h]; simp
    rw [sum_filter,← Equiv.sum_comp a (fun w => if p w = T then F w else 0)]
    simp_rw [hiff]
    rfl
  calc
    _ = ∑ U ∈ R.powerset, ∑ w, if p w = U then F (e (T ∆ U) w) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      simp [hp w]
    _ = _ := by
      rw [sum_congr rfl ha,sum_const,card_powerset,nsmul_eq_mul]
      push_cast
      rfl

theorem pivot_sample (ht : Toggle R p) (hr : ∀ w, p w ⊆ R) :
    ∃ change : Finset J → Ω → Ω, ∀ T ⊆ R, ∀ F : Ω → ℂ,
      (∑ w, F (change T w)) = 2^R.card * ∑ w with p w = T, F w := by
  obtain ⟨e,he⟩ := toggles ht
  exact ⟨fun T w => e (T ∆ p w) w,pivot_sum_exact hr he⟩

end UnitaryQFT.Encoding
