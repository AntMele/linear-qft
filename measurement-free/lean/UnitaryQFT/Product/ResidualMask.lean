import UnitaryQFT.Product.ResidualTail

/-! Mask words affect a Fourier coefficient only by a factor of
modulus at most one. The bound also holds when the mask carries
the extra scalar from the inner correlation. -/
noncomputable section
namespace UnitaryQFT.Product.Residual
open Finset
open scoped ComplexConjugate
variable {M : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]
  {J : Type} [Fintype J]

local notation "G" => Grid M I

variable {R : Type} [Fintype R] [Nonempty R]

def masked (data : G → ℂ) (B : R → G) (mask : R → ℂ) (x : G) :=
  (∑ r, data (x+B r) * mask r) / Fintype.card R

theorem translate_ave (f : G → ℂ) (b u : G) (a : ℂ) :
    coeff (fun x => f (x+b) * a) u = coeff f u * (wave u b * a) := by
  unfold coeff
  rw [div_mul_eq_mul_div,sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ ?_
  intro x
  simp only [show Equiv.addRight b x = x+b from rfl,neg_add,wave_add]
  have hw : wave u (-b) * wave u b = 1 := by
    rw [← wave_add,neg_add_cancel]
    simp [wave]
  linear_combination - f (x+b) * a * wave u (-x) * hw

theorem coeff_masked (f : G → ℂ) (B : R → G) {mask : R → ℂ} (h : ∀ r, ‖mask r‖ ≤ 1) (u : G) :
    ‖coeff (masked f B mask) u‖ ≤ ‖coeff f u‖ := by
  unfold masked
  rw [coeff_avg (fun r x => f (x+B r) * mask r),norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := R))]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_comm,← nsmul_eq_mul,← Finset.card_univ,← sum_const]
  refine sum_le_sum fun r _ => ?_
  rw [translate_ave,norm_mul,norm_mul,wave_norm,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h r)

theorem masked_tail (S : Finset G) (data : J → G → ℂ) (B : R → G)
    {mask : J → R → ℂ} (h : ∀ j r, ‖mask j r‖ ≤ 1) :
    tail S (shared (fun j => masked (data j) B (mask j))) ≤
      ∑ j, ∑ u ∈ univ \ S, ‖coeff (data j) u‖^2 := by
  rw [tail_shared]
  refine sum_le_sum fun j _ => ?_
  exact sum_le_sum fun u _ => pow_le_pow_left₀ (norm_nonneg _) (coeff_masked _ _ (h j) u) _

theorem shared_average (f : R → J → G → ℂ)
    (hf : ∀ r x, ∑ j, ‖f r j x‖^2 ≤ 1) :
    ∑ u, ‖coeff (fun x => (∑ r, shared (f r) x) / Fintype.card R) u‖ ≤ 1 := by
  simpa [tail] using tail_average ∅ (fun r => shared (f r)) (ε:=1)
    (fun r => by simpa [tail] using mass_shared (f r) (hf r))

end UnitaryQFT.Product.Residual
