import UnitaryQFT.Product.RemainderLabels

/-! Size and total weight of the list of dyadic terms. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Finset LinearQFT

variable {s p q : ℕ}

theorem exponent_bound (hp : 0 < p) (hs : p ≤ s) (i : Label s p q) :
    exponent i ≤ 4*s := by
  have hh := Nat.mul_le_mul_left p (Nat.le_of_lt_succ i.2.1.isLt)
  have he := (steps_bound s hp).2
  unfold exponent shift
  omega

theorem coeff_abs (hp : p = 8*q) (i : Label s p q) :
    |coeff i| ≤ 1 / (2:ℝ)^(6*q) := by
  by_cases h : sign s p (offset i) i.2.1.val = 0
  · simp only [coeff, h, Int.cast_zero, zero_div, abs_zero]
    positivity
  have he : 6*q ≤ exponent i := by
    have := shift_min h
    unfold exponent
    omega
  have ha : |(sign s p (offset i) i.2.1.val : ℝ)| = 1 := by
    rcases (signs s p (offset i) i.2.1.val).resolve_left h with h' | h' <;> simp [h']
  rw [coeff, abs_div, ha, abs_of_pos (by positivity : 0 < (2:ℝ)^exponent i)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)

theorem blocks_le (s : ℕ) (hq : 0 < q) : blocks s q ≤ s := by
  apply Nat.le_of_lt_succ
  rw [blocks, Nat.div_lt_iff_lt_mul hq]
  have := Nat.le_mul_of_pos_right s hq
  rw [Nat.succ_mul]
  omega

theorem label_cubic (hp : p = 8*q) (hq : 0 < q) (hs : p ≤ s) :
    Fintype.card (Label s p q) ≤ 16*s^3 := by
  have hb : blocks s q * q ≤ 2*s := by
    exact (Nat.div_mul_le_self (s+q-1) q).trans (by omega)
  have ht : steps s p + 1 ≤ 4*s := by
    have hpos : 0 < p := by omega
    have := (steps_bound s hpos).2
    have := Nat.le_mul_of_pos_left (steps s p) hpos
    omega
  simp only [Label, Fintype.card_prod, Fintype.card_fin]
  calc
    _ = (blocks s q*q)^2 * (steps s p+1) := by ring
    _ ≤ (2*s)^2 * (4*s) := Nat.mul_le_mul (Nat.pow_le_pow_left hb _) ht
    _ = _ := by ring

theorem label_dyadic (hp : p = 8*q) (hq : 0 < q) (hl : s ≤ 2^q) (hs : p ≤ s) :
    Fintype.card (Label s p q) ≤ 2^(4+3*q) := by
  refine (label_cubic hp hq hs).trans ?_
  rw [pow_add, mul_comm 3 q, pow_mul]
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hl _)

theorem label_card (hp : p = 8*q) (hq : 4 ≤ q) (hl : s ≤ 2^q) (hs : p ≤ s) :
    Fintype.card (Label s p q) ≤ 2^(6*q) :=
  (label_dyadic hp (by omega) hl hs).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem coeff_sum (hp : p = 8*q) (hq : 4 ≤ q) (hl : s ≤ 2^q) (hs : p ≤ s) :
    8 * (∑ i : Label s p q, |coeff i|) ≤ 1 / (2:ℝ)^q := by
  have hc : (Fintype.card (Label s p q):ℝ) ≤ (2:ℝ)^(4+3*q) := by
    exact_mod_cast label_dyadic hp (by omega) hl hs
  calc
    _ ≤ 8 * (∑ _i : Label s p q, 1 / (2:ℝ)^(6*q)) := by
      gcongr with i
      exact coeff_abs hp i
    _ = 8 * ((Fintype.card (Label s p q):ℝ) * (1 / (2:ℝ)^(6*q))) := by
      rw [sum_const, nsmul_eq_mul, card_univ]
    _ ≤ 8 * ((2:ℝ)^(4+3*q) * (1 / (2:ℝ)^(6*q))) := by gcongr
    _ = (2:ℝ)^(3+(4+3*q)) / (2:ℝ)^(6*q) := by rw [pow_add]; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), ←pow_add, one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
