import UnitaryQFT.Quantum.Amplification

/-!
Appendix A, implementing the scalar in the calibration lemma.

The extra register has N basis states. We work in the basis in which its
initialized vector is uniform, as after the initial layer of Hadamards.
The compression and the two reflections use the same initialized vector.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

/-- The state of the phase register immediately before the comparisons. -/
def flat (N : ℕ) : Ket (Fin N) := fun _ => (↑(Real.sqrt (N : ℝ)) : ℂ)⁻¹

theorem flat_len (hN : 0 < N) : len (flat N) = 1 := by
  apply (sq_eq_sq₀ (len_nonneg _) zero_le_one).mp
  have hn : (N : ℝ) ≠ 0 := by positivity
  simp [len_sq, flat, Complex.norm_real, inv_pow, Real.sq_sqrt, hn]

/-- Initialize the phase register in addition to the auxiliary registers of U. -/
def withPhaseRegister (J : Op A B) (N : ℕ) : Op A (B × Fin N) :=
  appendKet B (flat N) * J

/-- Apply the selected phase and U to distinct registers. -/
def applyPhase (U : Sq B) (p : Fin N → ℂ) : Sq (B × Fin N) :=
  onRight B (diagonal p) * onLeft U (Fin N)

/-- The scalar obtained upon returning the phase register to its initial state. -/
def meanPhase (p : Fin N → ℂ) : ℂ := (↑N : ℂ)⁻¹ * ∑ i, p i

theorem withPhaseRegister_iso {J : Op A B} (hJ : IsIso J) (hN : 0 < N) :
    IsIso (withPhaseRegister J N) := (append_iso (flat_len hN)).mul hJ

theorem applyPhase_iso {U : Sq B} (hU : IsIso U) {p : Fin N → ℂ} (hp : ∀ i, ‖p i‖ = 1) :
    IsIso (applyPhase U p) := ((diagonal_iso hp).onRight B).mul (hU.onLeft _)

private theorem flat_read (x : Ket B) (p : Fin N → ℂ) :
    (appendKet B (flat N))ᴴ *ᵥ pairKet x (diagonal p *ᵥ flat N) = meanPhase p • x := by
  have hs : (↑(Real.sqrt (N : ℝ)) : ℂ)⁻¹ * (↑(Real.sqrt (N : ℝ)) : ℂ)⁻¹ = (↑N : ℂ)⁻¹ := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  funext b
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [conjTranspose_apply, appendKet, of_apply,
    pairKet, apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
    Pi.smul_apply, smul_eq_mul, meanPhase]
  simp only [diag_vec, flat, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← hs]
  ring

omit [Fintype A] in
theorem phase_block (J : Op A B) (U : Sq B) (p : Fin N → ℂ) :
    zeroBlock (withPhaseRegister J N) (applyPhase U p) = meanPhase p • zeroBlock J U := by
  have h : (appendKet B (flat N))ᴴ * applyPhase U p * appendKet B (flat N) =
      meanPhase p • U := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [applyPhase, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, append_product,
      left_product, right_product, flat_read, smul_mulVec]
  rw [zeroBlock, withPhaseRegister, conjTranspose_mul, Matrix.mul_assoc Jᴴ,
    Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc _ (appendKet B (flat N)) J, h, Matrix.smul_mul,
    Matrix.mul_smul, zeroBlock, Matrix.mul_assoc]

/-- Compare the uniform register with three cumulative counts. -/
def fourPhase (N a b c : ℕ) (i : Fin N) : ℂ :=
  if i.val < a then 1 else if i.val < b then -1 else
    if i.val < c then Complex.I else -Complex.I

theorem fourPhase_unit (a b c : ℕ) (i : Fin N) : ‖fourPhase N a b c i‖ = 1 := by
  unfold fourPhase
  split_ifs <;> simp

private theorem prefix_sum {k : ℕ} (h : k ≤ N) (x : ℂ) :
    (∑ i : Fin N, if i.val < k then x else 0) = (k : ℂ) * x := by
  have filter : (Finset.range N).filter (· < k) = Finset.range k := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then x else 0), ← sum_filter, filter]
  simp

/-- The selected phases contribute the differences of consecutive counts. -/
theorem fourPhase_mean {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ N) :
    meanPhase (fourPhase N a b c) =
      (N : ℂ)⁻¹ * ((2 * a - b) + (2 * c - b - N) * Complex.I) := by
  have step (i : Fin N) : fourPhase N a b c i = -Complex.I +
      (if i.val < c then 2 * Complex.I else 0) +
      (if i.val < b then -1 - Complex.I else 0) + (if i.val < a then 2 else 0) := by
    unfold fourPhase
    split_ifs <;> first | omega | ring
  simp only [meanPhase, step, sum_add_distrib, prefix_sum hc, prefix_sum (hbc.trans hc),
    prefix_sum (hab.trans (hbc.trans hc)), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Cumulative probabilities for the phases 1, -1, i and -i. -/
def cutA (w : ℂ) : ℝ := (1 - |w.im| + w.re) / 2
def cutB (w : ℂ) : ℝ := 1 - |w.im|
def cutC (w : ℂ) : ℝ := 1 - (|w.im| - w.im) / 2

/-- The rounded phase selector, determined entirely by w and N. -/
def roundedPhase (N : ℕ) (w : ℂ) : Fin N → ℂ :=
  fourPhase N ⌊N * cutA w⌋₊ ⌊N * cutB w⌋₊ ⌊N * cutC w⌋₊

theorem roundedPhase_unit (w : ℂ) (i : Fin N) : ‖roundedPhase N w i‖ = 1 :=
  fourPhase_unit _ _ _ i

theorem roundedPhase_error {w : ℂ} (hw : |w.re| + |w.im| ≤ 1) (hN : 0 < N) :
    ‖meanPhase (roundedPhase N w) - w‖ ≤ 6 / N := by
  have h0 : 0 ≤ cutA w := by unfold cutA; linarith [neg_le_abs w.re]
  have h1 : cutA w ≤ cutB w := by unfold cutA cutB; linarith [le_abs_self w.re]
  have h2 : cutB w ≤ cutC w := by unfold cutB cutC; linarith [neg_le_abs w.im]
  have h3 : cutC w ≤ 1 := by unfold cutC; linarith [le_abs_self w.im]
  have hn : (0 : ℝ) < N := by positivity
  have mono {x y : ℝ} (h : x ≤ y) : ⌊N * x⌋₊ ≤ ⌊N * y⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left h hn.le)
  have tail : ⌊N * cutC w⌋₊ ≤ N := by simpa using mono h3
  let a := ⌊N * cutA w⌋₊
  let b := ⌊N * cutB w⌋₊
  let c := ⌊N * cutC w⌋₊
  have ha := Nat.floor_le (mul_nonneg hn.le h0)
  have hb := Nat.floor_le (mul_nonneg hn.le (h0.trans h1))
  have hc := Nat.floor_le (mul_nonneg hn.le (h0.trans (h1.trans h2)))
  have ha' := Nat.lt_floor_add_one (N * cutA w)
  have hb' := Nat.lt_floor_add_one (N * cutB w)
  have hc' := Nat.lt_floor_add_one (N * cutC w)
  let x : ℝ := 2 * a - b - N * w.re
  let y : ℝ := 2 * c - b - N - N * w.im
  have hre : 2 * cutA w - cutB w = w.re := by unfold cutA cutB; ring
  have him : 2 * cutC w - cutB w - 1 = w.im := by unfold cutC cutB; ring
  have hx : |x| ≤ 3 := by
    unfold x a b
    apply abs_le.mpr
    constructor <;> linarith [congrArg (fun r : ℝ => N * r) hre]
  have hy : |y| ≤ 3 := by
    unfold y c b
    apply abs_le.mpr
    constructor <;> linarith [congrArg (fun r : ℝ => N * r) him]
  have scaled : (N : ℂ) * (meanPhase (roundedPhase N w) - w) = x + (y : ℂ) * Complex.I := by
    have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [roundedPhase, fourPhase_mean (mono h1) (mono h2) tail, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hn', one_mul]
    unfold x y a b c
    push_cast
    conv => lhs; rhs; rhs; rw [← Complex.re_add_im w]
    ring
  apply (le_div_iff₀ hn).mpr
  rw [mul_comm, ← Real.norm_of_nonneg hn.le, ← Complex.norm_real, Complex.ofReal_natCast,
      ← norm_mul, scaled]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- The four phases suffice whenever the supplied value has modulus at least 0.71. -/
theorem reciprocal_in_diamond {t : ℂ} (ht : 71 / 100 ≤ ‖t‖) :
    let w := (2 * t)⁻¹
    |w.re| + |w.im| ≤ 1 ∧ ‖w‖ ≤ 1 ∧ w * t = (2 : ℂ)⁻¹ := by
  let w := (2 * t)⁻¹
  have ht0 : 0 < ‖t‖ := by linarith
  have hw : ‖w‖ ≤ 50 / 71 := by
    unfold w
    rw [norm_inv, norm_mul, inv_le_iff_one_le_mul₀ (mul_pos (by norm_num) ht0)]
    norm_num
    linarith
  have hw' : ‖w‖ ^ 2 ≤ (50 / 71 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hw'
  have hab : (|w.re| + |w.im|) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (|w.re| - |w.im|), sq_abs w.re, sq_abs w.im]
  refine ⟨le_of_sq_le_sq (by simpa only [one_pow] using hab) zero_le_one, hw.trans (by norm_num), ?_⟩
  have ht' := norm_pos_iff.mp ht0
  field_simp

variable [DecidableEq A] {J : Op A B} {U : Sq B} {V : Sq A} {δ : ℝ} {z t : ℂ}

/-- First round the scalar computed from t, then estimate the effect of replacing z by t. -/
theorem calibrated_block_error (hJ : IsIso J) (hU : IsIso U) (hV : IsIso V)
    (err : ‖zeroBlock J U - z • V‖ ≤ δ) (hz : 72 / 100 ≤ ‖z‖)
    (ht : ‖z - t‖ ≤ 1 / N) (hN : 100 ≤ N) :
    ‖meanPhase (roundedPhase N (2 * t)⁻¹) • zeroBlock J U - (2 : ℂ)⁻¹ • V‖ ≤ δ + 7 / N := by
  have hn : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < N := by omega
  have small : (1 : ℝ) / N ≤ 1 / 100 := by gcongr
  have ht' : 71 / 100 ≤ ‖t‖ := by linarith [norm_sub_norm_le z t]
  let w := (2 * t)⁻¹
  let h := meanPhase (roundedPhase N w)
  obtain ⟨hw, hw', heq⟩ := reciprocal_in_diamond ht'
  have hr : ‖h - w‖ ≤ 6 / N := roundedPhase_error hw hn'
  have second : ‖zeroBlock J U - t • V‖ ≤ δ + 1 / N := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z • V) _).trans (add_le_add err ?_)
    rw [← sub_smul, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (iso_op_le hV)).trans ht
  calc
    _ = ‖(h - w) • zeroBlock J U + w • (zeroBlock J U - t • V)‖ := by
      rw [smul_sub, smul_smul, sub_smul, sub_add_sub_cancel, show w * t = _ from heq]
    _ ≤ 6 / N + (δ + 1 / N) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      exact add_le_add
        ((mul_le_of_le_one_right (norm_nonneg _) (zeroBlock_contract hJ hU)).trans hr)
        ((mul_le_of_le_one_left (norm_nonneg _) hw').trans second)
    _ = _ := by ring

/-- Two forward calls and one inverse call with a phase register of size N. -/
def calibrated (J : Op A B) (U : Sq B) (N : ℕ) (t : ℂ) : Sq (B × Fin N) :=
  amplify (withPhaseRegister J N) (applyPhase U (roundedPhase N (2 * t)⁻¹))

theorem calibrated_iso (hJ : IsIso J) (hU : IsIso U) (hN : 0 < N) (t : ℂ) :
    IsIso (calibrated J U N t) :=
  amplify_iso (withPhaseRegister_iso hJ hN) (applyPhase_iso hU (roundedPhase_unit _))

/-- The calibration error on the whole initialized subspace, even for small N. -/
theorem calibrated_joint (hJ : IsIso J) (hU : IsIso U) (hV : IsIso V)
    (err : ‖zeroBlock J U - z • V‖ ≤ δ) (hz : 72 / 100 ≤ ‖z‖)
    (ht : ‖z - t‖ ≤ 1 / N) (hN : 0 < N) :
    ‖calibrated J U N t * withPhaseRegister J N - withPhaseRegister J N * V‖ ^ 2 ≤
      20 * δ + 400 / N := by
  have hK := withPhaseRegister_iso hJ hN
  have hn : (0 : ℝ) < N := by positivity
  by_cases large : 100 ≤ N
  · refine (amplify_bound hK (applyPhase_iso hU (roundedPhase_unit _)) hV).trans ?_
    rw [phase_block]
    have h := calibrated_block_error hJ hU hV err hz ht large
    simp only [div_eq_mul_inv] at h ⊢
    linarith [inv_nonneg.mpr hn.le]
  · have hW := calibrated_iso hJ hU hN t
    refine (joint_sq_le hK hW hV).trans ?_
    have hδ := (norm_nonneg _).trans err
    have small : (N : ℝ) ≤ 100 := by exact_mod_cast le_of_not_ge large
    have four : (4 : ℝ) ≤ 400 / N := (le_div_iff₀ hn).mpr (by linarith)
    have bound := (norm_sub_le (zeroBlock (withPhaseRegister J N) (calibrated J U N t)) V).trans
      (add_le_add (zeroBlock_contract hK hW) (iso_op_le hV))
    linarith

/-- Appendix A, calibration with m auxiliary phase qubits and absolute error 2⁻ᵐ. -/
theorem calibration {m : ℕ} (hJ : IsIso J) (hU : IsIso U) (hV : IsIso V)
    (err : ‖zeroBlock J U - z • V‖ ≤ δ) (hz : 72 / 100 ≤ ‖z‖)
    (ht : ‖z - t‖ ≤ 1 / (2 : ℝ) ^ m) :
    let K := withPhaseRegister J (2 ^ m)
    let W := calibrated J U (2 ^ m) t
    IsIso K ∧ IsIso W ∧ ‖W * K - K * V‖ ≤ 20 * Real.sqrt (δ + 1 / (2 : ℝ) ^ m) := by
  have hN : 0 < 2 ^ m := by positivity
  refine ⟨withPhaseRegister_iso hJ hN, calibrated_iso hJ hU hN t, ?_⟩
  have hδ := (norm_nonneg _).trans err
  have h := calibrated_joint hJ hU hV err hz (N := 2 ^ m) (by simpa using ht) hN
  push_cast at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end UnitaryQFT
