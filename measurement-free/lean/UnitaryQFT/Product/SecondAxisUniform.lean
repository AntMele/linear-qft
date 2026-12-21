import UnitaryQFT.Product.SecondAxis

/-! The two masks use a common acceptance fraction and band width.
A sufficiently large block supplies the uniform error estimate. -/
noncomputable section
namespace UnitaryQFT.Product.SecondAxis
open LinearQFT Finset Seed Residual
open scoped Classical ComplexConjugate Real

theorem small_eta {α : ℝ} (hα : 0 < α) :
    ∃ n : ℕ, ∀ {k m N : ℕ}, n ≤ N → m ≤ k → k*m = 2*N →
      6 * eta k m (α*N) ≤ 1/16 := by
  let c := (Real.log 2 - 1/2)*α
  have hc : 0 < c := mul_pos (by linarith [Real.log_two_gt_d9]) hα
  obtain ⟨n,hn⟩ := exists_nat_gt (256/c)
  refine ⟨max 8 n,?_⟩
  intro k m N hN hmk hkm
  have hk : 4 ≤ k := by
    have := Nat.mul_le_mul_left k hmk
    by_contra! h
    nlinarith [(le_max_left _ _).trans hN,Nat.mul_le_mul h.le h.le]
  have hk' : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have hm' : (m:ℝ) ≤ k := by exact_mod_cast hmk
  have hb : (m:ℝ)/(k:ℝ)^5 ≤ 1/256 := by
    have hp := pow_le_pow_left₀ (by norm_num) hk' 4
    have hpos : 0 < (k:ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hp hpos.le]
  have he : Seed.tail (α*N) ≤ 1/256 := by
    have hnn : (n:ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    have hs : 256 ≤ c*N := by linarith [(div_lt_iff₀ hc).mp (hn.trans_le hnn)]
    rw [Seed.tail,show -(Real.log 2 - 1/2)*(α*N) = -(c*N) by unfold c; ring,
      Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (c*N)])
  unfold eta
  linarith

variable {k C m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
local notation "G" => Grid (2^m) (Fin k)
local notation "P" => Planes R m

theorem factor_norm (F : Seed.Family k C R) (wi : ℕ) (Li : ℝ) (z : G) (r : P) :
    ‖secondFactor F F wi Li z r‖ ≤ 1 := by
  let f := fun s x => F.accepted (innerAngles F F wi r)
    (Mask.maskEquiv (Mask.translate F)) Li x s
  change ‖shared f z‖ ≤ 1
  rw [← inversion (shared f) z,cut]
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,wave_norm,mul_one] using mass_shared f
    (Mask.accepted_norm F (innerAngles F F wi r) Li)

theorem model_norm (F : Seed.Family k C R) (w : ℕ) (L : ℝ) (z y x : G) :
    ∑ i, ‖bandModel F F w w L L z y i x‖^2 ≤ 1 :=
  Transfer.perturbed_norm _ _ _ _ (factor_norm F w L z) x

theorem model_near (F : Seed.Family k C R) {w : ℕ} (hw : 28 ≤ w) {L : ℝ}
    (hl : (m:ℝ) * ((C:ℝ)+1) * k * (π^2 / 4^w) ≤ L/2)
    (he : 6*eta k m L ≤ 1/16) (x y : G) :
    ‖Represent.mixed (bandModel F F w w L L) x y - 1‖ ≤ 1/16 := by
  have he' : 0 ≤ 2*eta k m L := by unfold eta Seed.tail; positivity
  refine (Transfer.mixed_close F (outerAngles F w) L (fun z _ => secondFactor F F w L z)
    he' ?_ hw (fun _ _ => Band.angle_le _ _) hl (fun z _ => factor_norm F w L z) x y).trans
    (by linarith)
  intro z _ r
  exact inner_uniform (Mask.translate F) F (innerAngles F F w r) hw
    (Band.angle_le w _) hl (Mask.accepted_norm F _ L) z

end UnitaryQFT.Product.SecondAxis
