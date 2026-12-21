import UnitaryQFT.Product.RepresentTrial
import UnitaryQFT.Product.MaskRates
import UnitaryQFT.Product.TransferPerturb

/-! The Fourier bounds can be proved for the ideal amplitudes before
the two correlations. The physical circuit need only approximate
these amplitudes. Both correlations together cost a factor four
in the error, independently of the size of the transcript. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open LinearQFT LinearQFT.Circuit Finset Matrix Cyclic.Modular
open scoped ComplexConjugate

variable {J I : Type} [Fintype I] [DecidableEq I] [Fintype J] {m : ℕ} {ε : ℝ}
local notation "G" => W m I

private theorem pair_bound {a b c d : ℂ} (ha : ‖b‖ ≤ 1) (hb : ‖c‖ ≤ 1) :
    ‖a*conj b - c*conj d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c*conj b) _).trans ?_
  rw [← sub_mul,← mul_sub,← map_sub,norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) ha)
    (mul_le_of_le_one_left (norm_nonneg _) hb)

theorem shared_stable {f g : J → G → ℂ}
    (hf : ∀ x, ∑ i, ‖f i x‖^2 ≤ 1) (hg : ∀ x, ∑ i, ‖g i x‖^2 ≤ 1)
    (he : 0 ≤ ε) (h : ∀ x, ∑ i, ‖f i x - g i x‖^2 ≤ ε^2) (x : G) :
    ‖Residual.shared f x - Residual.shared g x‖ ≤ 2*ε := by
  simp only [Residual.shared,Residual.ac,← sum_div]
  rw [sum_comm (f:=fun i t => f i (t+x) * conj (f i t)),sum_comm (f:=fun i t => g i (t+x) * conj (g i t))]
  refine Transfer.average_difference fun y => ?_
  exact Transfer.cross_sub _ _ _ _ he (h (y+x)) (h y) (hg (y+x)) (hf y)

theorem mixed_mass {f : G → G → J → G → ℂ}
    (hf : ∀ z y x, ∑ i, ‖f z y i x‖^2 ≤ 1) (y : G) :
    ∑ i, ‖coeff (fun x => mixed f x y) i‖ ≤ 1 :=
  Residual.shared_average (fun z => f z y) (fun z => hf z y)

theorem mixed_bound {f : G → G → J → G → ℂ}
    (hf : ∀ z y x, ∑ i, ‖f z y i x‖^2 ≤ 1) (x y : G) : ‖mixed f x y‖ ≤ 1 := by
  rw [← inversion (fun t => mixed f t y) x,cut]
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,wave_norm,mul_one] using mixed_mass hf y

theorem both_stable {f g : G → G → J → G → ℂ}
    (hf : ∀ z y x, ∑ i, ‖f z y i x‖^2 ≤ 1) (hg : ∀ z y x, ∑ i, ‖g z y i x‖^2 ≤ 1)
    (he : 0 ≤ ε) (h : ∀ z y x, ∑ i, ‖f z y i x - g z y i x‖^2 ≤ ε^2) (x y : G) :
    ‖both f x y - both g x y‖ ≤ 4*ε := by
  have hh (t : G) : ‖mixed f x t - mixed g x t‖ ≤ 2*ε :=
    Transfer.average_difference (fun z => shared_stable (hf z t) (hg z t) he (h z t) x)
  refine Transfer.average_difference fun t => ?_
  refine (pair_bound (mixed_bound hf x t) (mixed_bound hg x (t+y))).trans ?_
  rw [show 4*ε = 2*ε+2*ε by ring]
  exact add_le_add (hh (t+y)) (hh t)

end UnitaryQFT.Product.Represent
