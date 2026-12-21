import UnitaryQFT.Product.DigitWeightProduct
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The acceptance probability is the product of truncated dyadic
expansions. There are two truncations per position. Their accumulated
error remains below the rounding budget even for k = s. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT Finset
open scoped Real Classical

variable {s k : ℕ}

private theorem digit_pair {x y : ℝ} (w : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ digitTotal w x * digitTotal w y ∧
    digitTotal w x * digitTotal w y ≤ x*y ∧ x*y ≤ 1 ∧
    x*y - digitTotal w x * digitTotal w y ≤ 2/2^(2^w) := by
  obtain ⟨hl,hu,he⟩ := digit_bounds w hx hx'
  obtain ⟨hl',hu',he'⟩ := digit_bounds w hy hy'
  refine ⟨mul_nonneg hl hl',mul_le_mul hu hu' hl' hx,
    (mul_le_of_le_one_left hy hx').trans hy',?_⟩
  have ha := mul_le_of_le_one_right (sub_nonneg.mpr hu) hy'
  have hb := mul_le_of_le_one_left (sub_nonneg.mpr hu') (hu.trans hx')
  rw [show (2:ℝ)/2^(2^w) = 1/2^(2^w) + 1/2^(2^w) by ring]
  nlinarith only [ha,hb,he,he']

private theorem digit_accum (f g : Fin k → ℝ) (ε : ℝ)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ g i ∧ g i ≤ 1 ∧ g i - f i ≤ ε)
    (S : Finset (Fin k)) :
    0 ≤ ∏ i ∈ S, f i ∧ (∏ i ∈ S, f i) ≤ (∏ i ∈ S, g i) ∧ (∏ i ∈ S, g i) ≤ 1 ∧
    (∏ i ∈ S, g i) - (∏ i ∈ S, f i) ≤ S.card*ε := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    obtain ⟨hl,hu,hg,he⟩ := ih
    obtain ⟨hl',hu',hg',he'⟩ := h i
    refine ⟨mul_nonneg hl' hl,mul_le_mul hu' hu hl (hl'.trans hu'),
      (mul_le_of_le_one_left (hl.trans hu) hg').trans hg,?_⟩
    have ha := mul_le_of_le_one_right (sub_nonneg.mpr hu') hg
    have hb := mul_le_of_le_one_left (sub_nonneg.mpr hu) (hu'.trans hg')
    nlinarith only [ha,hb,he,he']

theorem digit_bound (_hs : 1 ≤ s) (hk : k ≤ s) :
    (∑ z : Digits s k, digitWeight k z) ∈ Set.Icc
      ((π/4)^k / k.factorial - 1/(2:ℝ)^(32*s)) ((π/4)^k / k.factorial) := by
  let w := logSize s+6
  have hd := digit_accum _ _ _ (fun i : Fin k =>
    digit_pair (x:=π/4) (y:=1/((i.val+1:ℕ):ℝ)) w (by positivity)
    (by linarith [Real.pi_lt_four]) (by positivity)
    (div_le_self (by norm_num) (by exact_mod_cast Nat.succ_pos i.val))) univ
  have he : (∏ i : Fin k, π/4 * (1/((i.val+1:ℕ):ℝ))) = (π/4)^k / k.factorial := by
    simp only [prod_const,card_univ,Fintype.card_fin,prod_div_distrib,
      ← Nat.cast_prod,Fin.prod_univ_eq_prod_range (fun i => i+1),
      prod_range_add_one_eq_factorial,← mul_div_assoc,mul_one]
  rw [he,card_univ,Fintype.card_fin] at hd
  have hb : (k:ℝ)*(2/2^(2^w)) ≤ 1/2^(32*s) := by
    have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
    have hn : logSize s + 32*s ≤ 2^w := by
      unfold w
      rw [pow_add]
      have := Nat.lt_two_pow_self (n:=logSize s)
      omega
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k*2 ≤ 2^logSize s by omega))
      (by positivity)
  rw [digit_product]
  exact ⟨sub_le_comm.mp (hd.2.2.2.trans hb),hd.2.1⟩

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
