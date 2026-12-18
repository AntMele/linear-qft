import LinearQFT.Scaling.Length
import LinearQFT.Circuit.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
The accuracy may depend on n in any way subject to a fixed polynomial
lower envelope. This includes reciprocals of polynomials of positive degree.
-/

noncomputable section
namespace LinearQFT
open Factory Blocks Circuit Filter
open scoped Real

def Accuracy (n d : ℕ) (ε : ℝ) : Prop := 0 < ε ∧ ε < 1 ∧ 1 ≤ (n:ℝ)^d * ε

def PolynomialRegime (ε : ℕ → ℝ) : Prop := ∃ d : ℕ, ∀ᶠ n in atTop, Accuracy n d (ε n)

namespace Scaling
variable {n d b p Q L : ℕ} {ε : ℝ}

theorem ceilingBound (hn : 0 < n) (h : Accuracy n d ε) :
    128*(n:ℝ)/ε ≤ (2:ℝ)^((d+8)*bits n) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hε := h.1
  have hpow : (n:ℝ) ≤ (2:ℝ)^bits n := by exact_mod_cast (bits_fit n).le
  calc
    _ ≤ 128*(n:ℝ)^(d+1) := by
      rw [div_le_iff₀ hε, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h.2.2 (by positivity : 0 ≤ 128*(n:ℝ))]
    _ ≤ (2:ℝ)^7*((2:ℝ)^bits n)^(d+1) := by
      rw [show (128:ℝ) = 2^7 by norm_num]
      gcongr
    _ = (2:ℝ)^(7 + bits n*(d+1)) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith [bits_pos n]

theorem width_bound (hn : 0 < n) (h : Accuracy n d ε) :
    Blocks.width n (ε/8) ≤ (d+8)*bits n := by
  have hp := h.1
  apply min_le_of_right_le
  apply Nat.ceil_le.mpr
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  refine le_trans ?_ (ceilingBound hn h)
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_lt_four]) hp.le

theorem resources (s : Layout b n L) (hb : b ≤ n) :
    n ≤ (2*b)*copies L ∧ copies L*(2*b) ≤ 6*n ∧ (2*b)*(copies L + 1) ≤ 8*n := by
  have h := s.copies_bound
  have hl := s.linear hb
  constructor
  · rw [mul_assoc]; nlinarith
  constructor
  · rw [mul_comm (copies L),mul_assoc]; omega
  · rw [mul_assoc,mul_add,mul_one]; omega

theorem batch_log (hn : 0 < n) (h : Accuracy n d ε) (hp : 0 < p) (hq : p*(Q+1) ≤ 8*n) :
    Real.log (4*p*((Q:ℝ)+1)/(ε/4)) ≤ (↑(d+8 : ℕ):ℝ)*bits n*Real.log 2 := by
  have hε := h.1
  have hh : 4*p*((Q:ℝ)+1)/(ε/4) ≤ 128*(n:ℝ)/ε := by
    have hu : (p:ℝ)*(Q+1) ≤ 8*n := by exact_mod_cast hq
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hε.le
  have hh' := Real.log_le_log (by positivity) (hh.trans (ceilingBound hn h))
  rwa [Real.log_pow, Nat.cast_mul] at hh'

def thresholdFactor (S : Setup) (d : ℕ) :=
  max ⌈2 / S.family.tau⌉₊ ⌈((d:ℝ)+8)*Real.log 2 / S.κ⌉₊

def batchFactor (S : Setup) (d : ℕ) :=
  S.family.batch 0 + S.family.ratio * thresholdFactor S d

theorem need_bound (S : Setup) (hn : 0 < n) (h : Accuracy n d ε)
    (hp : 0 < p) (hq : p*(Q+1) ≤ 8*n) :
    S.need p Q (ε/4) ≤ thresholdFactor S d * bits n := by
  unfold Setup.need threshold
  refine max_le ?_ (Nat.ceil_le.mpr ?_)
  · exact (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (bits_pos _))
  have hk := S.decay
  have hc : ((d:ℝ)+8)*Real.log 2 / S.κ ≤ (thresholdFactor S d : ℝ) :=
    Nat.ceil_le.mp (le_max_right _ _)
  rw [Nat.cast_mul]
  have ht := batch_log hn h hp hq
  push_cast at ht
  calc
    _ ≤ ((d:ℝ)+8)*bits n*Real.log 2 / S.κ := div_le_div_of_nonneg_right ht hk.le
    _ = ((d:ℝ)+8)*Real.log 2 / S.κ * bits n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem batch_bound (S : Setup) (hn : 0 < n) (h : Accuracy n d ε)
    (hp : 0 < p) (hq : p*(Q+1) ≤ 8*n) :
    S.batch p Q (ε/4) ≤ batchFactor S d * bits n := by
  refine (S.upper _ _ _).trans ?_
  unfold batchFactor
  rw [add_mul, mul_assoc]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (bits_pos _))
    (Nat.mul_le_mul_left _ (need_bound S hn h hp hq))

end Scaling
end LinearQFT
