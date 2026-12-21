import UnitaryQFT.Quantum.Residual
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Appendix C. The word length prescribed in Section IV gives exponential
accuracy for the short transform. We use a sufficient condition on the
degree so that either ceiling convention for rounding up is easily checked.
-/

noncomputable section
namespace UnitaryQFT.Taylor
open Matrix LinearQFT
open scoped Matrix.Norms.L2Operator Real

variable {q r d l : ℕ}

/-- A quantitative bound on the size of the residual multiplier. -/
theorem eta_bound (hl : 1 ≤ l) (hr : r ≤ 2 ^ l) (hq : 256 * l ≤ q) :
    eta q r ≤ 1 / 2 ^ l := by
  rw [eta, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hr' : (r : ℝ) ≤ 2 ^ l := by exact_mod_cast hr
  calc
    _ ≤ (2 : ℝ) ^ 5 * (2 ^ l) ^ 2 * 2 ^ l := by
      have hpi : 6 * π ≤ 2 ^ 5 := by linarith [Real.pi_lt_four]
      gcongr
    _ = (2 : ℝ) ^ (5 + l * 2 + l) := by rw [pow_add, pow_add, pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The degree times the logarithmic scale must be at least the register width. -/
theorem eta_tail (hl : 1 ≤ l) (hr : r ≤ 2 ^ l) (hq : 256 * l ≤ q)
    (hd : q*r ≤ l*d) : 2 * eta q r ^ (d+1) ≤ 1 / 2 ^ (q*r) := by
  have he := eta_bound hl hr hq
  calc
    _ ≤ 2 * (1 / (2 : ℝ) ^ l) ^ (d+1) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold eta; positivity) he _) (by norm_num)
    _ ≤ _ := by
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, ← pow_mul,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        show (2 : ℝ) * 2 ^ (q*r) = 2 ^ (q*r+1) by rw [pow_succ']]
      apply pow_le_pow_right₀ (by norm_num)
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Ceiling of (q r) / l, with natural-number arithmetic. -/
def degree (q r l : ℕ) := (q*r + l - 1) / l

theorem degree_bound (q r : ℕ) (hl : 1 ≤ l) : q*r ≤ l * degree q r l := by
  let a := q*r + l - 1
  have h := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self (a / l))
  rw [Nat.succ_mul, Nat.mul_comm (a / l)] at h
  change q*r ≤ l * (a / l)
  omega

/-- For the exact choice of logarithmic scale and the rounded-up degree, the
Taylor tail is at most 2⁻ᴾ. -/
theorem prescribed_tail (hp : 0 < q*r) (hq : 256 * Nat.clog 2 (2*(q*r)) ≤ q) :
    let l := Nat.clog 2 (2*(q*r))
    eta q r ≤ 1 / 2 ∧ 2 * eta q r ^ (degree q r l + 1) ≤ 1 / 2 ^ (q*r) := by
  let l := Nat.clog 2 (2*(q*r))
  have hc : 2 * (q*r) ≤ 2 ^ l := Nat.le_pow_clog (by decide) _
  have hl : 1 ≤ l := by
    by_contra! h
    rw [show l = 0 by omega, pow_zero] at hc
    omega
  have hq' : 1 ≤ q := by
    by_contra! h
    simp [show q = 0 by omega] at hp
  have hr : r ≤ 2 ^ l := by
    have := Nat.mul_le_mul_right r hq'
    omega
  refine ⟨(eta_bound hl hr hq).trans ?_, eta_tail hl hr hq (degree_bound _ _ hl)⟩
  have h : (2 : ℝ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
  rw [pow_one] at h
  gcongr

variable {B : Type} [Fintype B] [DecidableEq B] {J : Op (Word (q*r)) B}
    {D : Process B (Word (q*r))} {A : Sq (Word (q*r))} {U : Shift (q*r) → Sq B}

/-- Quantitative version of the short-transform reduction. The implemented
Taylor series and the normalized overlap both need precision 2^(-2k).
After all work registers are discarded, the diamond error on the data
is at most 80 times 2^(-k). -/
theorem short_transform_reduction {k : ℕ} (hk : 2*k ≤ q*r) (hp : 0 < q*r)
    (hq : 256 * Nat.clog 2 (2*(q*r)) ≤ q) (even : q/2 + q/2 = q)
    (hD : Discards J D) (hJ : IsIso J) (hA : ‖A‖ ≤ 1) (hu : ∀ i, IsIso (U i))
    (impl : ∀ i, ‖zeroBlock J (U i) - approximation (near q r) (residual q r) A
      (degree q r (Nat.clog 2 (2*(q*r)))) i‖ ≤ 1 / 2 ^ (2*k))
    (overlap : ‖((retainedMatrix (near q r))ᴴ * A).trace / (2 : ℂ) ^ (q*r) - targetOverlap‖ ≤
      1 / 2 ^ (2*k)) :
    let K := appendWork J (uniformShifts (q*r))
    let L := withPhaseRegister K (2 ^ (q*r))
    let W := calibrated K (multiplex U) (2 ^ (q*r)) targetScale
    let discard := (readRight (B × Shift (q*r)) (Fin (2 ^ (q*r)))).seq
      ((readRight B (Shift (q*r))).seq D)
    Process.diamond ((Process.single (W * L)).seq discard) (fourierChannel (q*r)) ≤
      80 / 2 ^ k := by
  obtain ⟨small, tail⟩ := prescribed_tail hp hq
  refine (qft_after_taylor _ even small hD hJ hA hu impl overlap).trans ?_
  have hpow : (1 : ℝ) / 2 ^ (q*r) ≤ 1 / 2 ^ (2*k) := by gcongr; norm_num
  have ht := tail.trans hpow
  rw [show (80 : ℝ) / 2 ^ k = 40 * (2 / 2 ^ k) by ring]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (by norm_num)
  rw [div_pow, ← pow_mul, Nat.mul_comm k 2]
  simp only [div_eq_mul_inv] at hpow ht ⊢
  linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (2*k))⁻¹ by positivity]

end UnitaryQFT.Taylor
