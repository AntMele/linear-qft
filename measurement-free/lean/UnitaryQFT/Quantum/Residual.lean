import UnitaryQFT.Quantum.Taylor

/-!
Appendix C. We group the omitted bit products by word pair before taking
norms. Each pair is the product of two normalized word values and a weight
at most 2⁻⁽ᑫ⁄²⁾. This gives a dimension-independent bound for the Taylor
remainder, uniformly in the chosen shifts.
-/

noncomputable section
namespace UnitaryQFT.Taylor
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator Real

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Divide a w-bit number by 2^w. -/
def frac (w x : ℕ) : ℝ := ((x % 2 ^ w : ℕ) : ℝ) / 2 ^ w

theorem frac_norm (w x : ℕ) : ‖(↑(frac w x) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, frac, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity),
    one_mul]
  exact_mod_cast (Nat.mod_lt x (show 0 < 2 ^ w by positivity)).le

/-- A distant pair uses the full input word. A neighboring pair uses only its low half. -/
def omittedWidth (q r d : ℕ) : ℕ := if d+2 < r then q else q/2

def omittedWeight (q r d : ℕ) : ℝ :=
  if d+2 ≤ r then 2 ^ omittedWidth q r d * 2 ^ q / (2 ^ q) ^ (r-d) else 0

theorem weight_bound (q r d : ℕ) (even : q/2 + q/2 = q) :
    0 ≤ omittedWeight q r d ∧ omittedWeight q r d ≤ 1 / 2 ^ (q/2) := by
  unfold omittedWeight omittedWidth
  split_ifs
  · refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add,
      ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    have h := Nat.mul_le_mul_left q (show 3 ≤ r-d by omega)
    omega
  · refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add,
      ← pow_mul, show r-d = 2 by omega, show q/2+q+q/2 = q*2 by omega]
  all_goals exact ⟨le_rfl, by positivity⟩

theorem factor_word (q r d x y : ℕ) (hx : x < 2 ^ q) (hy : y < 2 ^ q) :
    residualTerm q r d x y =
      omittedWeight q r d * frac q y * frac (omittedWidth q r d) x := by
  unfold residualTerm omittedWeight omittedWidth frac
  rw [Nat.mod_eq_of_lt hy]
  split_ifs <;> first | omega | skip
  all_goals try rw [Nat.mod_eq_of_lt hx]
  all_goals try rw [show r-d = 2 by omega]
  all_goals field_simp
  all_goals ring

theorem one_word_norm (q r d : ℕ) (even : q/2 + q/2 = q)
    (f g : X → ℕ) (hf : ∀ x, f x < 2 ^ q) (hg : ∀ y, g y < 2 ^ q) (A : Sq X) :
    ‖(Matrix.of fun y x => (↑(residualTerm q r d (f x) (g y)) : ℂ) * A y x)‖ ≤
      1 / 2 ^ (q/2) * ‖A‖ := by
  let l := fun y => (↑(frac q (g y)) : ℂ)
  let u := fun x => (↑(frac (omittedWidth q r d) (f x)) : ℂ)
  have he : (Matrix.of fun y x => (↑(residualTerm q r d (f x) (g y)) : ℂ) * A y x) =
      (↑(omittedWeight q r d) : ℂ) • (diagonal l * A * diagonal u) := by
    ext y x
    rw [Matrix.of_apply, factor_word _ _ _ _ _ (hf x) (hg y), Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold l u
    push_cast
    ring
  obtain ⟨hc, hc'⟩ := weight_bound q r d even
  rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  refine mul_le_mul hc' ?_ (norm_nonneg _) (by positivity)
  have hl : ‖diagonal l‖ ≤ 1 := mask_norm (fun y => frac_norm _ _)
  have hu : ‖diagonal u‖ ≤ 1 := mask_norm (fun x => frac_norm _ _)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)

/-- The residual multiplier with any shifts or fixed values of either argument. -/
def residualMap (q r : ℕ) (f g : X → Word (q*r)) (A : Sq X) : Sq X :=
  Matrix.of fun y x => (↑(residual q r (f x) (g y)) : ℂ) * A y x

theorem residual_norm (q r : ℕ) (even : q/2 + q/2 = q)
    (f g : X → Word (q*r)) (A : Sq X) :
    ‖residualMap q r f g A‖ ≤ (r : ℝ) ^ 2 / 2 ^ (q/2) * ‖A‖ := by
  let Xw := fun i x => wordDigit q (f x).val i
  let Yw := fun j y => wordDigit q (g y).val j
  let M := fun i j => Matrix.of fun y x =>
    (↑(residualTerm q r (i+j) (Xw i x) (Yw j y)) : ℂ) * A y x
  have he : residualMap q r f g A = ∑ i ∈ range r, ∑ j ∈ range r, M i j := by
    ext y x
    simp only [residualMap, residual, wordPhase, M, Xw, Yw, Matrix.sum_apply, Matrix.of_apply,
      Complex.ofReal_sum, sum_mul]
  rw [he]
  calc
    _ ≤ ∑ _i ∈ range r, ∑ _j ∈ range r, 1 / 2 ^ (q/2) * ‖A‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i _
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j _
      exact one_word_norm q r (i+j) even (Xw i) (Yw j)
        (fun _ => Nat.mod_lt _ (by positivity)) (fun _ => Nat.mod_lt _ (by positivity)) A
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

variable {P q r : ℕ}

/-- The two local phases and the two reversible shifts. -/
def localPart (Φ : Angle P) (A : Sq (Word P)) (i : Shift P) : Sq (Word P) :=
  diagonal (fun y => turn (-Φ i.1 (y-i.2))) *
    A.submatrix (Equiv.subRight i.2) (Equiv.addRight i.1) *
    diagonal (fun x => turn (Φ x i.2))

theorem localPart_norm (Φ : Angle P) {A : Sq (Word P)} (hA : ‖A‖ ≤ 1) (i : Shift P) :
    ‖localPart Φ A i‖ ≤ 1 := by
  have ha := (operator_error_iff A 0 zero_le_one).mpr (by simpa using hA)
  have he := (operator_error_iff _ _ zero_le_one).mp
    (ha.coords (Equiv.subRight i.2) (Equiv.addRight i.1))
  rw [show (0 : Sq (Word P)).submatrix (Equiv.subRight i.2) (Equiv.addRight i.1) = 0 from rfl,
    sub_zero] at he
  rw [localPart]
  refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _)
    (iso_op_le (diagonal_iso (fun _ => norm_turn _))))
  exact (norm_mul_le _ _).trans (mul_le_one₀ (iso_op_le (diagonal_iso (fun _ => norm_turn _)))
    (norm_nonneg _) he)

/-- The three residual phases in Eq. (combined), converted from turns to radians. -/
def combined (R : Angle P) (i : Shift P) : Sq (Word P) :=
  Matrix.of fun y x => (↑(2 * π * (R (x+i.1) (y-i.2) + R x i.2 - R i.1 (y-i.2))) : ℂ) * Complex.I

theorem corrected_identity (Φ R : Angle P) (A : Sq (Word P)) (i : Shift P) :
    correctedTerm Φ R A i = (7 / 8 : ℂ) • correct (combined R i) (localPart Φ A i) := by
  ext y x
  simp only [correctedTerm, correctedPhase, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    correct, combined, localPart, Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply]
  rw [turn_add, sub_eq_add_neg (Φ x i.2), turn_add]
  change _ = (7 / 8 : ℂ) * (turn (R (x+i.1) (y-i.2) + R x i.2 - R i.1 (y-i.2)) *
    (turn (-Φ i.1 (y-i.2)) * A (y-i.2) (x+i.1) * turn (Φ x i.2)))
  ring

/-- An upper bound for the induced norm, using the number r of words. -/
def eta (q r : ℕ) : ℝ := 6 * π * (r : ℝ) ^ 2 / 2 ^ (q/2)

theorem combined_norm (even : q/2 + q/2 = q) (i : Shift (q*r)) (A : Sq (Word (q*r))) :
    ‖applyEntries (combined (residual q r) i) A‖ ≤ eta q r * ‖A‖ := by
  let L := residualMap q r (fun x => x+i.1) (fun y => y-i.2) A
  let M := residualMap q r id (fun _ => i.2) A
  let N := residualMap q r (fun _ => i.1) (fun y => y-i.2) A
  have he : applyEntries (combined (residual q r) i) A =
      ((↑(2 * π) : ℂ) * Complex.I) • (L + M - N) := by
    ext y x
    simp only [applyEntries, combined, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.add_apply, L, M, N, residualMap, id_eq]
    push_cast
    ring
  let b := (r : ℝ) ^ 2 / 2 ^ (q/2) * ‖A‖
  have hl : ‖L‖ ≤ b := residual_norm _ _ even _ _ _
  have hm : ‖M‖ ≤ b := residual_norm _ _ even _ _ _
  have hn : ‖N‖ ≤ b := residual_norm _ _ even _ _ _
  rw [he, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * π * ((b + b) + b) := by
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hl hm)) hn)) (by positivity)
    _ = _ := by unfold eta b; ring

/-- Degree-d Taylor correction with the prescribed normalization. -/
def approximation (Φ R : Angle P) (A : Sq (Word P)) (d : ℕ) (i : Shift P) : Sq (Word P) :=
  (7 / 8 : ℂ) • ∑ k ∈ range (d+1), term (combined R i) (localPart Φ A i) k

/-- A dimension-independent uniform bound for all shifts. -/
theorem approximation_error (even : q/2 + q/2 = q) (small : eta q r ≤ 1 / 2)
    {A : Sq (Word (q*r))} (hA : ‖A‖ ≤ 1) (d : ℕ) (i : Shift (q*r)) :
    ‖approximation (near q r) (residual q r) A d i -
      correctedTerm (near q r) (residual q r) A i‖ ≤ 2 * eta q r ^ (d+1) := by
  rw [corrected_identity, approximation, ← smul_sub, norm_smul, norm_sub_rev]
  have h : ‖(7 / 8 : ℂ)‖ ≤ 1 := by norm_num
  refine (mul_le_of_le_one_left (norm_nonneg _) h).trans ?_
  exact remainder (localPart_norm _ hA _) (combined_norm even i)
    (by unfold eta; positivity) small d

/-- The gate implementation of the truncated series and the overlap remain explicit hypotheses. -/
theorem qft_after_taylor {B : Type} [Fintype B] [DecidableEq B]
    {J : Op (Word (q*r)) B} {D : Process B (Word (q*r))}
    {A : Sq (Word (q*r))} {U : Shift (q*r) → Sq B} {δ ε : ℝ} (d : ℕ)
    (even : q/2 + q/2 = q) (small : eta q r ≤ 1 / 2)
    (hD : Discards J D) (hJ : IsIso J) (hA : ‖A‖ ≤ 1) (hu : ∀ i, IsIso (U i))
    (impl : ∀ i, ‖zeroBlock J (U i) - approximation (near q r) (residual q r) A d i‖ ≤ δ)
    (overlap : ‖((retainedMatrix (near q r))ᴴ * A).trace / (2 : ℂ) ^ (q*r) - targetOverlap‖ ≤ ε) :
    let K := appendWork J (uniformShifts (q*r))
    let L := withPhaseRegister K (2 ^ (q*r))
    let W := calibrated K (multiplex U) (2 ^ (q*r)) targetScale
    let discard := (readRight (B × Shift (q*r)) (Fin (2 ^ (q*r)))).seq
      ((readRight B (Shift (q*r))).seq D)
    Process.diamond ((Process.single (W * L)).seq discard) (fourierChannel (q*r)) ≤
      40 * Real.sqrt (δ + 2 * eta q r ^ (d+1) + (7 / 8) * ε + 1 / (2 : ℝ) ^ (q*r)) := by
  refine shift_calibration_diamond hD even hJ hu ?_ overlap
  intro i
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (impl i) (approximation_error even small hA d i))

end UnitaryQFT.Taylor
