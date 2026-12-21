import UnitaryQFT.Product.FiniteTree

/-! A choice of the degree for every array size. If q is the scale,
the larger degree is q^24, the block length is 1024 q^10, and q^4 is
at most a constant times the logarithm of the number of positions. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset
open scoped Classical

def digits (n : ℕ) := Nat.log 2 (4*n)+1

private theorem large_pow {i : ℕ} (hi : 20 ≤ i) : 12*i ≤ 2^i := by
  induction i,hi using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

private theorem available (n : ℕ) : ∃ i : ℕ, 20 ≤ i ∧ 32*digits n ≤ 16^i := by
  refine ⟨20+32*digits n,by omega,?_⟩
  exact le_trans (by omega : 32*digits n ≤ 20+32*digits n)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 16) _))

def sizeIndex (n : ℕ) := Nat.find (available n)
def scale (n : ℕ) := 2^sizeIndex n

theorem scale_min (n : ℕ) : 1048576 ≤ scale n := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.find_spec (available n)).1

theorem scale_degree (n : ℕ) : (scale n)^12 ≤ 2^(scale n) := by
  unfold scale
  rw [← pow_mul,mul_comm (sizeIndex n)]
  exact Nat.pow_le_pow_right (by decide) (large_pow (Nat.find_spec (available n)).1)

theorem scale_upper (n : ℕ) : (scale n)^4 ≤ 2^80 * digits n := by
  let i := sizeIndex n
  have he : 20 ≤ i := (Nat.find_spec (available n)).1
  have hd : 1 ≤ digits n := Nat.succ_pos _
  change (2^i)^4 ≤ _
  rw [← pow_mul,mul_comm i,pow_mul]
  change 16^i ≤ _
  by_cases hh : i = 20
  · rw [hh]
    exact (by decide : (16:ℕ)^20 ≤ 2^80).trans (Nat.le_mul_of_pos_right _ hd)
  have hu : 16^(i-1) < 32*digits n := by
    by_contra! h
    exact (Nat.find_min (available n) (show i-1 < i by omega)) ⟨by omega,h⟩
  have hi : 16^i = 16^(i-1)*16 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hi]
  omega

theorem scale_covers (n p : ℕ) :
    4*(n:ℝ)*p < Real.exp (((scale (n*p)^2 : ℕ):ℝ)^2/32) := by
  let L := digits (n*p)
  have he : 32*L ≤ scale (n*p)^4 := by
    rw [scale,← pow_mul,mul_comm (sizeIndex _),pow_mul]
    exact (Nat.find_spec (available _)).2
  calc
    _ < (2:ℝ)^L := by
      rw [mul_assoc]
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4*(n*p))
    _ ≤ (Real.exp 1)^L := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp,le_div_iff₀ (by norm_num),
        mul_comm,Nat.cast_pow,← pow_mul]
      exact_mod_cast he

theorem loss_bound {q : ℕ} (hq : 1 ≤ q) :
    loss q (q^12) ≤ 6100000*q^41 := by
  have hp (i : ℕ) (h : i ≤ 41) := Nat.pow_le_pow_right hq h
  unfold loss Net.penalty
  nlinarith only [hp 24 (by decide),hp 12 (by decide),hp 28 (by decide),hp 36 (by decide),
    hp 37 (by decide),hp 25 (by decide),hp 40 (by decide),Nat.zero_le (q^41)]

theorem log_loss (n : ℕ) :
    loss (scale n) (scale n ^12) ≤ 6100000*(2^80*digits n)^11 := by
  have hq : 1 ≤ scale n := (show 1 ≤ 1048576 by decide).trans (scale_min n)
  apply (loss_bound hq).trans
  exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_right hq (by decide : 41 ≤ 4*11))
    (by rw [pow_mul]; exact Nat.pow_le_pow_left (scale_upper n) _))

end UnitaryQFT.Product.Cyclic.Sample
