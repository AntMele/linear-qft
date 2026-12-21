import UnitaryQFT.Fourier.IdealCalibration
import UnitaryQFT.Quantum.Residual

/-!
# An explicit overlap bound for Appendix I

The normalized overlap requires only a bound on the error of each
column. Summing the omitted word phases gives a slightly weaker
bound than the manuscript, sufficient at the chosen width.
-/

noncomputable section
namespace UnitaryQFT.Subword
open LinearQFT Matrix Finset
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q k r d : ℕ}

private theorem fraction_le (q x : ℕ) : 0 ≤ Taylor.frac q x ∧ Taylor.frac q x ≤ 1 := by
  unfold Taylor.frac
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast (Nat.mod_lt x (by positivity : 0 < 2^q)).le

private theorem residual_bound (even : q/2 + q/2 = q) (x y : Word (q*r)) :
    |residual q r x y| ≤ (r:ℝ)^2 / 2^(q/2) := by
  unfold residual wordPhase
  calc
    _ ≤ ∑ _i ∈ range r, ∑ _j ∈ range r, (1:ℝ)/2^(q/2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
      have hx : wordDigit q x.val i < 2^q := Nat.mod_lt _ (by positivity)
      have hy : wordDigit q y.val j < 2^q := Nat.mod_lt _ (by positivity)
      rw [Taylor.factor_word _ _ _ _ _ hx hy]
      obtain ⟨hw, hw'⟩ := Taylor.weight_bound q r (i+j) even
      obtain ⟨ha, ha'⟩ := fraction_le q (wordDigit q y.val j)
      obtain ⟨hb, hb'⟩ := fraction_le (Taylor.omittedWidth q r (i+j)) (wordDigit q x.val i)
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) hb').trans
        ((mul_le_of_le_one_right hw ha').trans hw')
    _ = _ := by simp; ring

def phaseError (q r : ℕ) := 2 * π * ((r:ℝ)^2 / 2^(q/2))

theorem column_bound (even : q/2 + q/2 = q) (x : Word (q*r)) :
    len ((qft (q*r) - retainedMatrix (near q r)) *ᵥ basis x) ≤ phaseError q r := by
  let P := q*r
  have hc (y : Word (q*r)) :
      ‖qft (q*r) y x - retainedMatrix (near q r) y x‖ ≤ ‖sc P‖ * phaseError q r := by
    rw [qft_apply, retainedMatrix, Matrix.of_apply, ← split_words q r even, turn_add,
      ← mul_sub, ← mul_sub_one, norm_mul, norm_mul, norm_turn, one_mul]
    exact mul_le_mul_of_nonneg_left ((turn_small _).trans
      (mul_le_mul_of_nonneg_left (residual_bound even x y) (by positivity))) (norm_nonneg _)
  apply le_of_sq_le_sq _ (by unfold phaseError; positivity)
  rw [len_sq, mul_basis]
  refine (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hc y) 2).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, card_word, Nat.cast_pow, Nat.cast_ofNat, mul_pow,
    norm_sc_sq]
  unfold P
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem overlap_difference (even : q/2 + q/2 = q) (W : Sq (Word (q*r))) (hw : ‖W‖ ≤ 1) :
    ‖((qft (q*r))ᴴ * W).trace / (2:ℂ)^(q*r) -
      ((retainedMatrix (near q r))ᴴ * W).trace / (2:ℂ)^(q*r)‖ ≤ phaseError q r := by
  let V := retainedMatrix (near q r)
  have hc (i : Word (q*r)) : ‖((qft (q*r)-V)ᴴ * W) i i‖ ≤ phaseError q r := by
    have hu := cauchy ((qft (q*r)-V) *ᵥ basis i) (W *ᵥ basis i)
    have hW := (op_norm_iff W zero_le_one).mpr hw (basis i)
    rw [len_basis, one_mul] at hW
    have h := hu.trans ((mul_le_of_le_one_right (len_nonneg _) hW).trans (column_bound even i))
    rw [mul_basis, mul_basis] at h
    simpa only [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  rw [← sub_div, ← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.conjTranspose_sub,
    norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity), Matrix.trace]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hc i)).trans ?_)
  simp [mul_comm]

def overlap {p : ℕ} (W : Sq (Word p)) : ℂ :=
  ((qft p)ᴴ * W).trace / (2:ℂ)^p

theorem overlap_error (even : q/2 + q/2 = q) {A : Sq (Register q k)} {δ : ℝ}
    (he : Near A (comparisonBlock q k) δ) :
    ‖overlap A - 1‖ ≤ δ + phaseError q (2*(k+1)) + k * loss q := by
  let W := comparisonBlock q k
  let V := retainedMatrix (near q (2*(k+1)))
  let z := (Vᴴ * W).trace / (2:ℂ)^(q*(2*(k+1)))
  have ha : ‖overlap A - overlap W‖ ≤ δ := trace_stability (qft_iso _) he
  have hb : ‖overlap W - z‖ ≤ phaseError q (2*(k+1)) :=
    overlap_difference even _ (comparison_contract q k even)
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ (overlap W) _).trans (add_le_add ha hb)) ?_)
  have hz : z = (1 - (loss q:ℂ))^k := (word_overlap q k even).1
  have hlo := loss_nonneg q
  have hhi := loss_le_one q
  have hu : (1 - loss q)^k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have ht := one_add_mul_le_pow (a := -loss q) (by linarith) k
  rw [← sub_eq_add_neg, mul_neg] at ht
  rw [hz, show (1 - (loss q:ℂ))^k - 1 = Complex.ofReal ((1-loss q)^k - 1) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonpos (by linarith)]
  linarith

theorem subword_budget (even : q/2 + q/2 = q) (hq : 0 < q)
    (hd : d = q * (2*(k+1))) (hd' : 4 ≤ d)
    (width : 8 * Nat.clog 2 (2*d) ≤ q) :
    phaseError q (2*(k+1)) + k * loss q ≤ 1/20 := by
  have hr : 2*(k+1) ≤ d := by rw [hd]; exact Nat.le_mul_of_pos_left _ hq
  have hqd : q ≤ d := by rw [hd]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hr' : ((2*(k+1):ℕ):ℝ) ≤ d := by exact_mod_cast hr
  have hd4 : (4:ℝ) ≤ d := by exact_mod_cast hd'
  have hk : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
  have hq' : (q:ℝ) ≤ d := by exact_mod_cast hqd
  have hL : (2*(d:ℝ))^4 ≤ 2^(q/2) := by
    calc
      _ ≤ ((2:ℝ)^Nat.clog 2 (2*d))^4 := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) (2*d)
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have he : phaseError q (2*(k+1)) ≤ 8 * (d:ℝ)^2 / 2^(q/2) := by
    unfold phaseError
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (by linarith [Real.pi_le_four]) (pow_le_pow_left₀ (by positivity) hr' 2)
        (by positivity) (by norm_num)) (by positivity)
  have hl : (k:ℝ) * loss q ≤ 4 * (d:ℝ)^2 / 2^(q/2) := by
    have hg : 2 * (1 + Real.log ((2:ℝ)^q)) ≤ 4 * d := by
      rw [Real.log_pow]
      have hlog : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) q)]
    refine (mul_le_mul hk (loss_bound even) (loss_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans_eq (by ring)) (by positivity)
  refine (add_le_add he hl).trans ?_
  rw [← add_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  have hs : (16:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (d:ℝ))]) hL

/-- The overlap conclusion of Lemma I.1, allowing error 1/20 in the
implementation of the ideal two-layer block. -/
theorem subword_overlap (even : q/2 + q/2 = q) (hq : 0 < q)
    (hd : d = q * (2*(k+1))) (hd' : 4 ≤ d) (width : 8 * Nat.clog 2 (2*d) ≤ q)
    {A : Sq (Register q k)} (he : Near A (comparisonBlock q k) (1/20)) :
    9/10 ≤ ‖overlap A‖ := by
  have h := norm_sub_norm_le (1:ℂ) (overlap A)
  rw [norm_one, norm_sub_rev] at h
  linarith [overlap_error even he, subword_budget even hq hd hd' width]

/-- With ideal word gates the XOR circuit itself has overlap at least 19/20. -/
theorem ideal_subword_overlap (even : q/2 + q/2 = q) (hq : 0 < q)
    (hd : d = q * (2*(k+1))) (hd' : 4 ≤ d) (width : 8 * Nat.clog 2 (2*d) ≤ q) :
    IsIso (comparisonUnitary q k) ∧
    19/20 ≤ ‖overlap (zeroBlock (init (Register q k) (0:Flags q k)) (comparisonUnitary q k))‖ := by
  refine ⟨comparison_iso q k, ?_⟩
  rw [init_block, comparison_block _ _ even]
  have h := norm_sub_norm_le (1:ℂ) (overlap (comparisonBlock q k))
  rw [norm_one, norm_sub_rev] at h
  linarith [overlap_error even (near_self (comparisonBlock q k)), subword_budget even hq hd hd' width]

end UnitaryQFT.Subword
