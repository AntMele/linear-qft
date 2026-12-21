import UnitaryQFT.Recenter.Rounding

/-! Generating the only P-bit entry of the inverse-power table.
The multiplier and square root use the smallest strictly larger
power-of-two width. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

open Fast

def allocation (s r : ℕ) := (2*Root.bits s r+2).log2+1

theorem enough (s r : ℕ) : 2*Root.bits s r+2 ≤ 2^allocation s r := Nat.lt_log2_self.le

theorem allocation_bound (hs : s ≤ p) {r : ℕ} (hr : r ≤ prec p) :
    allocation s r ≤ p+10 := by
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt (by positivity)).mpr
  rw [pow_add]
  have hp := Nat.lt_two_pow_self (n:=p)
  unfold Root.bits
  unfold prec at hr
  omega

def long (s p : ℕ) : Charged Gaussian :=
  let u := compute (allocation s (prec p)) s (prec p)
  let l := compute (allocation s (128*p)) s (128*p)
  ⟨truncate s p u.out l.out,u.cost+l.cost+4*scan (2^allocation s (prec p))⟩

theorem long_error (hs : 2 ≤ s) (p : ℕ) :
    ‖t s p - (long s p).out.val (2^p)‖ ≤ 3/2^(2^p) := by
  simp only [long,compute_eq (enough ..)]
  exact approximation hs p

theorem long_small (hs : 2 ≤ s) (hp : 4 ≤ p) :
    ‖(long s p).out.val (2^p)‖ ≤ 1/4 := by
  have he := long_error hs p
  rw [norm_sub_rev] at he
  refine (norm_le_norm_sub_add _ (t s p)).trans ((add_le_add he (t_bound hs p)).trans ?_)
  have h₀ : 4 ≤ 2^p := by
    exact (by decide : 4 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) hp)
  have hh (n : ℕ) (hn : 4 ≤ n) : (16:ℝ) ≤ 2^n :=
    (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) hn)
  have hl := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by norm_num) (hh _ h₀)
  have hu := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num) (hh (32*p) (by omega))
  linarith

theorem grow {a b d : ℕ} (h : a ≤ b) : time a d ≤ time b d :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
    (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem long_cost :
    ∃ B : ℕ, ∀ {s p : ℕ}, s ≤ p → (long s p).cost ≤ B*time p 18 := by
  obtain ⟨A,hA⟩ := compute_budget
  obtain ⟨C,hC⟩ := scan_bound
  refine ⟨(2*A+8*C)*Fast.factor 10 17,fun {s p} hs => ?_⟩
  have ht (r : ℕ) (hr : r ≤ prec p) :
      (compute (allocation s r) s r).cost ≤ (p+1)*A*(Fast.factor 10 17*time p 17) :=
    (hA ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.succ_le_succ hs))
      ((grow (allocation_bound hs hr)).trans (Fast.shift ..)))
  have hh : 128*p ≤ prec p := by
    have := Nat.lt_two_pow_self (n:=p)
    unfold prec; omega
  have hw : scan (2^allocation s (prec p)) ≤ 2*C*(Fast.factor 10 17*time p 17) := by
    refine (hC _).trans ?_
    have he := (grow (d:=0) (allocation_bound hs (le_refl (prec p)))).trans
      ((raise _ (by decide : 0 ≤ 17)).trans (Fast.shift p 10 17))
    simp only [time,pow_zero,mul_one] at he
    have hx : 1 ≤ 2^allocation s (prec p) := Nat.one_le_pow _ _ (by decide)
    unfold time
    nlinarith
  simp only [long]
  refine (Nat.add_le_add (Nat.add_le_add (ht _ le_rfl) (ht _ hh)) (Nat.mul_le_mul_left _ hw)).trans ?_
  rw [show time p 18 = time p 17*(p+1) by unfold time; ring]
  linarith [Nat.zero_le (C*Fast.factor 10 17*time p 17*p)]

end UnitaryQFT.Preprocessing.Calibration.Recenter
