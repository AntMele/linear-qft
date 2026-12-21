import UnitaryQFT.Product.TransferBudget
import UnitaryQFT.Product.ResidualShift
import UnitaryQFT.Product.RepresentMass

/-! Input to the change of modulus. It suffices to control the first
Fourier tail of the uncorrelated slice in ℓ¹ and the second in ℓ².
The autocorrelation supplies the ℓ¹ estimates needed on both axes. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic Residual
open scoped Classical ComplexConjugate
variable {M p D n r t : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

local notation "G" => Grid M I

theorem product_mass {f g : G → ℂ}
    (hf : ∑ u, ‖coeff f u‖ ≤ 1) (hg : ∑ u, ‖coeff g u‖ ≤ 1) :
    ∑ u, ‖coeff (fun x => f x * conj (g x)) u‖ ≤ 1 := by
  simp_rw [product_coeff]
  refine (sum_le_sum fun u _ => norm_sum_le _ _).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun v _ => ?_) hg
  rw [← sum_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (Equiv.sum_comp (Equiv.addRight v) (fun u => ‖coeff f u‖)).le.trans hf

theorem second_mass {A : G → G → ℂ}
    (hm : ∀ y, ∑ u, ‖coeff (fun x => A x y) u‖ ≤ 1)
    (ha : ∀ x y, ‖A x y‖ ≤ 1) :
    (∀ y, ∑ u, ‖coeff (fun x => second A x y) u‖ ≤ 1) ∧
    (∀ x, ∑ u, ‖coeff (second A x) u‖ ≤ 1) := by
  constructor
  · intro y
    simpa only [tail,sdiff_empty] using (tail_average (∅ : Finset G)
      (fun t x => A x (t+y) * conj (A x t)) (ε:=1)
      (fun t => by simpa only [tail,sdiff_empty] using product_mass (hm (t+y)) (hm t)))
  intro x
  have h := mass_shared (fun (_ : Unit) => A x) (fun t => by
    simpa using pow_le_one₀ (norm_nonneg _) (ha x t) (n:=2))
  rw [show shared (fun (_ : Unit) => A x) = second A x by funext y; simp [shared,second]] at h
  exact h

theorem second_bounds {A : G → G → ℂ}
    (ha : ∀ x y, ‖A x y‖ ≤ 1) (hb : ∀ x y, ‖A x y - 1‖ ≤ 1/16) :
    (∀ x y, ‖second A x y‖ ≤ 1) ∧ (∀ x y, ‖second A x y - 1‖ ≤ 1/8) := by
  have hg : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  constructor
  · intro x y
    rw [second,ac,norm_div,Complex.norm_natCast,div_le_iff₀ hg,one_mul]
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s:=univ) (fun (t:G) _ => show ‖A x (t+y) * conj (A x t)‖ ≤ 1 by
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_one₀ (ha _ _) (norm_nonneg _) (ha _ _))
  intro x y
  have h (t : G) : ‖A x (t+y) * conj (A x t) - 1‖ ≤ 1/8 := by
    rw [show A x (t+y) * conj (A x t) - 1 =
      (A x (t+y)-1)*conj (A x t)+conj (A x t-1) by rw [map_sub,map_one]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,RCLike.norm_conj,RCLike.norm_conj]
    have := mul_le_of_le_one_right (norm_nonneg (A x (t+y)-1)) (ha x t)
    linarith [hb x (t+y),hb x t]
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [second,ac,div_sub_one hc,show (∑ t, A x (t+y)*conj (A x t)) - Fintype.card G =
    ∑ t, (A x (t+y)*conj (A x t)-1) by rw [sum_sub_distrib]; simp,
    norm_div,Complex.norm_natCast,div_le_iff₀ hg]
  exact (norm_sum_le _ _).trans (by simpa [mul_comm] using sum_le_sum (s:=univ) (fun t _ => h t))

end UnitaryQFT.Product.Transfer
