import UnitaryQFT.Shifts.SeedMask

/-!
For a fixed second input, the mean of the accepted vector equals the
good-character vector exactly. Centering first gives an error at most
twice the missing mass, by bounding a translated covariance by the variance.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset
open scoped Real Classical ComplexConjugate

variable {D S : Type} [Fintype D] [Fintype S]

def energy (f : D → S → ℂ) : ℝ := ∑ t, ∑ s, ‖f t s‖^2

def pairing (e : D ≃ D) (f : D → S → ℂ) : ℂ := ∑ t, ∑ s, f (e t) s * conj (f t s)

theorem pairing_id (f : D → S → ℂ) : pairing (Equiv.refl _) f = (energy f : ℂ) := by
  simp [energy, pairing, Complex.mul_conj, Complex.sq_norm]

theorem pairing_le (e : D ≃ D) (f : D → S → ℂ) : ‖pairing e f‖ ≤ energy f := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t, ((∑ s, ‖f (e t) s‖^2) + (∑ s, ‖f t s‖^2))/2 := by
      refine sum_le_sum fun t _ => (norm_sum_le _ _).trans ?_
      rw [← sum_add_distrib, sum_div]
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖f (e t) s‖ - ‖f t s‖)]
    _ = _ := by
      rw [← sum_div, sum_add_distrib, Equiv.sum_comp e (fun t => ∑ s, ‖f t s‖^2)]
      unfold energy
      ring

def center (f : D → S → ℂ) (v : S → ℂ) := fun t s => f t s - v s

theorem pairing_center (e : D ≃ D) (f : D → S → ℂ) (v : S → ℂ)
    (hm : ∀ s, ∑ t, f t s = (Fintype.card D : ℂ) * v s) :
    pairing e (center f v) =
      pairing e f - ((Fintype.card D : ℝ) * (∑ s, ‖v s‖^2) : ℝ) := by
  rw [pairing, pairing, sum_comm, sum_comm (f := fun t s => f (e t) s * conj (f t s))]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have h (t : D) : center f v (e t) s * conj (center f v t s) =
      f (e t) s * conj (f t s) - (f (e t) s * conj (v s) + v s * conj (f t s)) +
        v s * conj (v s) := by
    simp only [center, map_sub]
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    Equiv.sum_comp e (fun t => f t s), ← mul_sum, ← map_sum, hm, map_mul, map_natCast,
    sum_const, card_univ, nsmul_eq_mul, ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
  ring

theorem variance (f : D → S → ℂ) (v : S → ℂ)
    (hm : ∀ s, ∑ t, f t s = (Fintype.card D : ℂ) * v s) :
    energy (center f v) = energy f - (Fintype.card D : ℝ) * (∑ s, ‖v s‖^2) := by
  apply Complex.ofReal_injective
  rw [← pairing_id, pairing_center _ _ _ hm, pairing_id, Complex.ofReal_sub]

theorem error_bound [Nonempty D] (e : D ≃ D) (f : D → S → ℂ) (v : S → ℂ)
    (hm : ∀ s, ∑ t, f t s = (Fintype.card D : ℂ) * v s)
    (hn : ∀ t, ∑ s, ‖f t s‖^2 ≤ 1) {δ : ℝ} (hδ : 1 - δ ≤ ∑ s, ‖v s‖^2) :
    ‖pairing e f / (Fintype.card D : ℂ) - 1‖ ≤ 2*δ := by
  have hn' : energy f ≤ Fintype.card D := by
    refine (sum_le_sum (fun t _ => hn t)).trans ?_
    simp
  have hc : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  let T := (Fintype.card D : ℝ) * (∑ s, ‖v s‖^2)
  have he : T ≤ Fintype.card D := by
    have hh : 0 ≤ energy (center f v) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rw [variance _ _ hm] at hh
    exact (sub_nonneg.mp hh).trans hn'
  have hz : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [div_sub_one hz, norm_div, Complex.norm_natCast, div_le_iff₀ hc]
  calc
    _ ≤ ‖pairing e f - (T:ℂ)‖ + ‖(Fintype.card D:ℂ) - T‖ := by
      simpa using norm_sub_le (pairing e f - (T:ℂ)) ((Fintype.card D:ℂ) - T)
    _ ≤ energy (center f v) + (Fintype.card D - T) := by
      refine add_le_add ?_ ?_
      · rw [← pairing_center _ _ _ hm]
        exact pairing_le _ _
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
    _ ≤ _ := by
      rw [variance _ _ hm]
      unfold T
      nlinarith [mul_le_mul_of_nonneg_left hδ hc.le]

end UnitaryQFT.Seed
