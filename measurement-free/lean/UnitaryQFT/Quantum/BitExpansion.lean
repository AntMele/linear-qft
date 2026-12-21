import UnitaryQFT.Quantum.Implementation
import LinearQFT.Fourier.Digits

/-! The Boolean tests of Appendix K specialized to the three omitted
phases. Expand each word separately and use the same coefficient table
for every shift. All bit positions are counted from the low end. -/

noncomputable section
namespace UnitaryQFT.Taylor
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator Real

variable {q r : ℕ}

def weight (w : ℕ) (i : Fin w) : ℝ := 2^i.val / 2^w

theorem bit_sum (w x : ℕ) :
    ∑ i : Fin w, (weight w i : ℂ) * (if x.testBit i.val then 1 else 0) = (frac w x : ℂ) := by
  have h := congrArg (Nat.cast : ℕ → ℂ) (binary_prefix x w)
  push_cast at h
  simp only [digit_if, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  rw [frac, Complex.ofReal_div, Complex.ofReal_natCast, ← h, Finset.sum_div]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (2:ℂ)^i * (if x.testBit i then 1 else 0) / ↑((2:ℝ)^w))]
  apply sum_congr rfl
  intro i _
  unfold weight
  push_cast
  ring

theorem total_weight (w : ℕ) : ∑ i : Fin w, weight w i ≤ 1 := by
  have h : ∑ i ∈ range w, (2:ℝ)^i = 2^w - 1 := by
    induction w with
    | zero => simp
    | succ w ih => rw [sum_range_succ, ih, pow_succ]; ring
  simp only [weight, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i), h]
  rw [div_le_iff₀ (by positivity)]
  linarith

abbrev PairIndex (q r : ℕ) :=
  Σ p : Fin r × Fin r, Fin q × Fin (omittedWidth q r (p.1.val+p.2.val))

def readX (j : PairIndex q r) (x : Word (q*r)) :=
  (wordDigit q x.val j.1.1.val).testBit j.2.2.val

def readY (j : PairIndex q r) (y : Word (q*r)) :=
  (wordDigit q y.val j.1.2.val).testBit j.2.1.val

def scale (j : PairIndex q r) : ℝ :=
  omittedWeight q r (j.1.1.val+j.1.2.val) * weight q j.2.1 * weight _ j.2.2

theorem scale_nonneg (even : q/2 + q/2 = q) (j : PairIndex q r) : 0 ≤ scale j := by
  have h := (weight_bound q r (j.1.1.val+j.1.2.val) even).1
  unfold scale weight
  positivity

theorem scale_budget (even : q/2 + q/2 = q) :
    ∑ j : PairIndex q r, scale j ≤ (r:ℝ)^2 / 2^(q/2) := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _p : Fin r × Fin r, 1 / (2:ℝ)^(q/2) := by
      apply sum_le_sum
      rintro ⟨i,j⟩ _
      let d := i.val+j.val
      let w := omittedWidth q r d
      have hh := weight_bound q r d even
      rw [Fintype.sum_prod_type]
      change (∑ a : Fin q, ∑ b : Fin w, omittedWeight q r d * weight q a * weight w b) ≤ _
      simp only [← mul_sum, ← sum_mul]
      exact (mul_le_of_le_one_right (mul_nonneg hh.1
        (sum_nonneg fun _ _ => by unfold weight; positivity)) (total_weight w)).trans
        ((mul_le_of_le_one_right hh.1 (total_weight q)).trans hh.2)
    _ = _ := by simp [sq, div_eq_mul_inv]

theorem scale_identity (x y : Word (q*r)) :
    ∑ j : PairIndex q r, (scale j : ℂ) * (if readY j y then 1 else 0) *
      (if readX j x then 1 else 0) = (residual q r x y : ℂ) := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type, residual, wordPhase]
  simp only [Complex.ofReal_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range r,
    (residualTerm q r (i+j) (wordDigit q x.val i) (wordDigit q y.val j) : ℂ))]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j =>
    (residualTerm q r (i.val+j) (wordDigit q x.val i.val) (wordDigit q y.val j) : ℂ))]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type, factor_word q r (i.val+j.val)
      (wordDigit q x.val i.val) (wordDigit q y.val j.val) (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity)), Complex.ofReal_mul, Complex.ofReal_mul,
    ← bit_sum, ← bit_sum]
  simp only [mul_sum (a := (omittedWeight q r (i.val+j.val):ℂ)), sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [scale, readX, readY, Complex.ofReal_mul]
  ring


abbrev ResidualIndex (q r : ℕ) := Fin 3 × PairIndex q r

/-- The three groups represent R(x+a,y-b), R(x,b), and -R(a,y-b).
The same bit tests are used after substituting the indicated arguments. -/
def residualTests (q r : ℕ) : ShiftTests (q*r) (ResidualIndex q r) where
  input i j x := readX j.2 (if j.1 = 0 then x+i.1 else if j.1 = 1 then x else i.1)
  output i j y := readY j.2 (if j.1 = 1 then i.2 else y-i.2)
  coeff j := if j.1 = 2 then -((2*π:ℝ):ℂ) * Complex.I * scale j.2
    else ((2*π:ℝ):ℂ) * Complex.I * scale j.2

theorem residual_generator (i : Shift (q*r)) :
    ((residualTests q r).atShift i).asTests.generator = combined (residual q r) i := by
  ext y x
  simp only [ShiftTests.atShift, BitTests.asTests, Tests.generator, residualTests,
    combined, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.succ_zero_eq_one, Fin.isValue]
  simp (config := { decide := true }) only [↓reduceIte, add_zero, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_sub]
  rw [← scale_identity, ← scale_identity, ← scale_identity]
  simp only [mul_assoc, ← mul_sum]
  ring

theorem residual_budget (hp : 0 < q*r) (hq : 256 * Nat.clog 2 (2*(q*r)) ≤ q)
    (even : q/2 + q/2 = q) : ∑ i, ‖(residualTests q r).coeff i‖ ≤ 1 / 8 := by
  let l := Nat.clog 2 (2*(q*r))
  have hl : 1 ≤ l := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hc : 2 * (q*r) ≤ 2 ^ l := Nat.le_pow_clog (by decide) _
  have hqr : q ≤ q*r := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hp)
  have hr : r ≤ 2^l := by
    have := Nat.le_mul_of_pos_left r (Nat.pos_of_mul_pos_right hp)
    omega
  have he := eta_bound hl hr hq
  have hn (i : ResidualIndex q r) :
      ‖(residualTests q r).coeff i‖ = 2*π * scale i.2 := by
    simp only [residualTests]
    split <;> simp [Complex.norm_real,Real.norm_of_nonneg (scale_nonneg even _), Real.pi_pos.le]
  calc
    _ = 3 * (2*π * ∑ j : PairIndex q r, scale j) := by
      simp only [hn, Fintype.sum_prod_type, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ 3 * (2*π * ((r:ℝ)^2 / 2^(q/2))) := by gcongr; exact scale_budget even
    _ = eta q r := by unfold eta; ring
    _ ≤ 1 / 2^l := he
    _ ≤ 1 / 8 := by
      have h : (8:ℝ) ≤ 2 ^ l := by exact_mod_cast (show 8 ≤ 2 ^ l by omega)
      gcongr

end UnitaryQFT.Taylor
