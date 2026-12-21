import UnitaryQFT.Shifts.SeedCorrelation

/-!
The uniform correlation estimate specializes to the exact finite average
in the transcript formula. Masks are represented by a bijection. The
circuit-specific condition is that the accepted amplitudes have norm at
most one, as they do for a projected column of a unitary.
-/

noncomputable section
namespace UnitaryQFT.Seed.Family
open LinearQFT Subword Finset
open scoped Real Classical ComplexConjugate

variable {k C m w : ℕ} {R D : Type} [Fintype R] [DecidableEq R] [Fintype D]
variable (F : Family k C R) (a : Fin m → (Fin k ⊕ R) → ℝ)
variable (M : (D × Planes R m) ≃ Planes (Fin k ⊕ R) m)

def accepted (L : ℝ) (u : D) (s : Planes R m) :=
  if weight (F.guess s) ≤ L then
    (∑ r, amplitude a (F.guess s) (M (u,r))) / Fintype.card (Planes R m) else 0

theorem accepted_mean [Nonempty D] (L : ℝ) (s : Planes R m) :
    ∑ u, F.accepted a M L u s = (Fintype.card D : ℂ) * F.tau a L s := by
  by_cases h : weight (F.guess s) ≤ L
  · simp only [accepted,tau,if_pos h]
    rw [← sum_div, ← Fintype.sum_prod_type
      (fun z : D × Planes R m => amplitude a (F.guess s) (M z)),
      M.sum_comp (amplitude a (F.guess s)), ← coeff_mean, ← Fintype.card_congr M,
      Fintype.card_prod, Nat.cast_mul]
    have hd : (Fintype.card D:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have hr : (Fintype.card (Planes R m):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    field_simp
  · simp [accepted,tau,h]

theorem uniform [Nonempty D] (hw : 28 ≤ w) (h : ∀ j i, |a j i| ≤ π / 2^w)
    {L : ℝ} (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2)
    (hn : ∀ t, ∑ s, ‖F.accepted a M L t s‖^2 ≤ 1) (e : D ≃ D) :
    ‖(∑ t, ∑ s, F.accepted a M L (e t) s * conj (F.accepted a M L t s)) /
      (Fintype.card D : ℂ) - 1‖ ≤ 2*eta k m L :=
  error_bound e _ _ (F.accepted_mean a M L) hn (F.good_mass a hw h hl)

end UnitaryQFT.Seed.Family
