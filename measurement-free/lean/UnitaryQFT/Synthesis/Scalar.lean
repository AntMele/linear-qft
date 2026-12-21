import UnitaryQFT.Circuit.Amplify

/-!
Physical scalar synthesis for the block calibrations in Appendix A.

Three threshold comparisons suffice for the four phases 1, -1, i, -i.
We first implement scalars in their convex hull. One amplification step
extends the construction to the entire closed unit disk, with no extra
precision assumption at its boundary. The circuit bounds are existential.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit LinearQFT.Compiler
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {m : ℕ}

private theorem quarterThreshold {t : ℕ} (ht : t ≤ 2^m) :
    Phase 3 (fun x : Word m => if x.val < t then 1 else -Complex.I) (100*(m+1)) (m+3) := by
  have hc := ((Phase.single (-1 : Word 2) (by decide : 2 ≤ 3)).right (Word m)).through
    (Sign.add_cost m t)
  apply ((Sign.clean hc).mono (by rw [width_bool]; omega) (by rw [width_bool]; omega)).change
  intro x
  change (if (Sign.add t (x,zeros Bool)).2 then χ (-1 : Word 2) else 1) = _
  rw [zeros_bool, Sign.add_bit t ht, χ_neg, Sign.quarter, Complex.conj_I]
  by_cases h : x.val < t <;> simp [h, not_le, le_of_not_gt]

/-- At each successive cut, multiply the current phase by -1, -i and -1. -/
theorem fourPhase_cost {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 2^m) :
    Phase 3 (fun x : Word m => fourPhase (2^m) a b c ((ZMod.finEquiv _).symm x))
      (300*(m+1)) (m+3) := by
  have ht := ((threshold (hab.trans (hbc.trans hc))).mul
    (quarterThreshold (hbc.trans hc))).mul (threshold hc)
  apply (ht.mono (by omega) (by omega)).change
  intro x
  have he : ((ZMod.finEquiv (2^m)).symm x).val = x.val := by
    have hv (n : ℕ) [NeZero n] (y : ZMod n) : ((ZMod.finEquiv n).symm y).val = y.val := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ _ => rfl
    exact hv (2^m) x
  simp only [Sign.flip, fourPhase, he]
  split_ifs <;> first | omega | ring

/-- After the final Hadamards, the zero entry is the mean of the selected phases. -/
theorem meanPhase_cost (f : Fin (2^m) → ℂ)
    (hf : Phase 3 (fun x : Word m => f ((ZMod.finEquiv _).symm x)) (300*(m+1)) (m+3)) :
    ∃ V : Sq (Word m), Gates 3 V (302*(m+1)) (m+3) ∧ V 0 0 = meanPhase f := by
  obtain ⟨H,hH,hh⟩ := plus_cost (P := 3) m
  rw [zeros_word, mul_basis] at hh
  have he (j : Word m) : H j 0 = sc m := congrFun hh j
  have hc := (hH.adjoint.mul (hf.gate.mul hH)).mono
    (by omega : m+(300*(m+1)+m) ≤ 302*(m+1)) (by omega : max 0 (max (m+3) 0) ≤ m+3)
  refine ⟨_,hc,?_⟩
  have hstar : star (sc m) = sc m := by simp [sc]
  have hs : (∑ j : Word m, f ((ZMod.finEquiv _).symm j)) = ∑ i, f i :=
    Fintype.sum_equiv (ZMod.finEquiv _).toEquiv.symm _ _ fun _ => rfl
  rw [Matrix.mul_apply, meanPhase]
  simp only [diagonal_mul, conjTranspose_apply, he, hstar, ← Finset.mul_sum,
    ← Finset.sum_mul, hs]
  rw [mul_comm _ (sc m), ← mul_assoc, sc_mul]
  push_cast
  rfl

theorem rounded_register (m : ℕ) {z : ℂ} (hz : |z.re| + |z.im| ≤ 1) :
    ∃ V : Sq (Word m), Gates 3 V (302*(m+1)) (m+3) ∧
      V 0 0 = meanPhase (roundedPhase (2^m) z) := by
  have h1 : cutA z ≤ cutB z := by unfold cutA cutB; linarith [le_abs_self z.re]
  have h2 : cutB z ≤ cutC z := by unfold cutB cutC; linarith [neg_le_abs z.im]
  have h3 : cutC z ≤ 1 := by unfold cutC; linarith [le_abs_self z.im]
  let N := 2^m
  have mono {x y : ℝ} (h : x ≤ y) : ⌊N * x⌋₊ ≤ ⌊N * y⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have tail : ⌊N * cutC z⌋₊ ≤ N := by simpa using mono h3
  exact meanPhase_cost (roundedPhase N z) (fourPhase_cost (mono h1) (mono h2) tail)

theorem diamond_register (m : ℕ) {z : ℂ} (hz : |z.re| + |z.im| ≤ 1) :
    ∃ V : Sq (Word m), Gates 3 V (302*(m+1)) (m+3) ∧ ‖V 0 0 - z‖ ≤ 6/(2:ℝ)^m := by
  obtain ⟨V,hV,e⟩ := rounded_register m hz
  refine ⟨V,hV,?_⟩
  rw [e]
  simpa using roundedPhase_error hz (by positivity : 0 < (2:ℕ)^m)


/-- The scalar cubic on a one-dimensional zero block reaches every point
of the disk from a preimage of modulus at most one half. -/
theorem scalar_cubic_inverse {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ w : ℂ, ‖w‖ ≤ 1 / 2 ∧ 3*w - 4*(w*conj w*w) = z := by
  by_cases hz0 : z = 0
  · exact ⟨0, by norm_num, by simp [hz0]⟩
  let f : ℝ → ℝ := fun r => 3*r - 4*r^3
  have hf : Continuous f := by unfold f; fun_prop
  have hi : ‖z‖ ∈ Set.Icc (f 0) (f (1/2)) := by
    constructor
    · simp [f]
    · norm_num [f]; exact hz
  obtain ⟨r,⟨hr0,hr1⟩,hr⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    hf.continuousOn hi
  let w : ℂ := ↑(r / ‖z‖) * z
  have hw : ‖w‖ = r := by
    rw [show w = _ from rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr0 (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz0)]
  have he : (3 - 4*r^2) * (r / ‖z‖) = 1 := by
    rw [← mul_div_assoc, div_eq_iff (norm_ne_zero_iff.mpr hz0), one_mul, ← hr]
    unfold f
    ring
  have he' : (3 - 4*(r:ℂ)^2) * ↑(r / ‖z‖) = 1 := by exact_mod_cast he
  refine ⟨w, hw.le.trans hr1, ?_⟩
  rw [Complex.mul_conj',hw]
  unfold w
  linear_combination z * he'

private theorem scalar_block (U : Sq (Word m)) :
    zeroBlock (init Unit (0 : Word m)) (onRight Unit U) = U 0 0 • (1 : Sq Unit) := by
  ext i j
  cases i; cases j
  rw [read_block]
  simp [onRight_apply]

private theorem scalar_cubic (w : ℂ) :
    cubic (w • (1 : Sq Unit)) = (3*w - 4*(w*conj w*w)) • (1 : Sq Unit) := by
  ext i j
  cases i; cases j
  simp [cubic, mul_assoc]

private theorem scalar_norm (w : ℂ) : ‖w • (1 : Sq Unit)‖ = ‖w‖ := by
  rw [norm_smul, norm_one, mul_one]


/-- Implement the scalar cubic by applying the two reflections to the
entire selector register. The extra factor Unit carries no qubits. -/
theorem amplify_scalar {U : Sq (Word m)} {g a : ℕ} (hU : Gates 3 U g a)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ∃ V : Sq (Word m), Gates 3 V (3*g + 300*(m+1)) (a+m+3) ∧
      ‖V 0 0 - (3*w - 4*(w*conj w*w))‖ ≤ 10 * ‖U 0 0 - w‖ := by
  let J := init Unit (0 : Word m)
  let W := amplify J (onRight Unit U)
  let e := (Equiv.uniqueProd (Word m) Unit).symm
  have he : Wiring e := by
    intro j
    rcases j with h | j
    · cases h
    · exact ⟨j, fun _ => rfl⟩
  have hW : Gates 3 W (3*g + 300*(m+1)) (a+m+3) :=
    amplification_cost (hU.right Unit)
  let V := W.submatrix e e
  have hb : zeroBlock J W = V 0 0 • (1 : Sq Unit) := by
    ext i j
    cases i; cases j
    unfold J
    rw [read_block, smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rfl
  have eq : zeroBlock J W = cubic (zeroBlock J (onRight Unit U)) :=
    amplify_cubic (init_iso _) (hU.right Unit).iso
  have herr := cubic_error (zeroBlock_contract (init_iso (0 : Word m)) (hU.right Unit).iso)
    ((scalar_norm w).le.trans hw)
  rw [← eq, hb, scalar_cubic, scalar_block, ← sub_smul, ← sub_smul,
    scalar_norm, scalar_norm] at herr
  exact ⟨V,hW.view he,herr⟩

/-- Synthesize any complex scalar z in the closed unit disk to absolute
error 2⁻ˡ with a linear number of gates and a linear number of work qubits. -/
theorem scalar_register (l : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ V : Sq (Word (l+6)), Gates 3 V (1206*(l+7)) (2*l+18) ∧
      ‖V 0 0 - z‖ ≤ 1/(2:ℝ)^l := by
  obtain ⟨w, hw, hwz⟩ := scalar_cubic_inverse hz
  have hd : |w.re| + |w.im| ≤ 1 := by
    linarith [Complex.abs_re_le_norm w, Complex.abs_im_le_norm w]
  obtain ⟨U,hU,hu⟩ := diamond_register (l+6) hd
  obtain ⟨V,hV,hv⟩ := amplify_scalar hU hw
  refine ⟨V,hV.mono (by omega) (by omega),?_⟩
  rw [hwz] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 10)).trans ?_)
  rw [pow_add]
  field_simp
  norm_num


variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {w g a : ℕ}

/-- On disjoint registers the compressed blocks multiply. The selector
and the original work register are packed into a single word. -/
theorem rescale_by_register {U : Sq (A × Word w)} (h : Gates 3 U g a)
    {H : Sq (Word m)} {k b : ℕ} (hH : Gates 3 H k b) :
    ∃ V : Sq (A × Word (w+m)), Gates 3 V (k+g) (max b a) ∧
      zeroBlock (init A 0) V = H 0 0 • zeroBlock (init A 0) U := by
  have hc := (((hH.right _).mul (h.left (Word m))).view (sign_wire A w m))
  refine ⟨_,hc,?_⟩
  ext i j
  rw [read_block, submatrix_apply, sign_zero, sign_zero, separate_entry, smul_apply,
    read_block, smul_eq_mul, mul_comm]

/-- Multiply an arbitrary encoded operator by z using a separate register. -/
theorem complex_rescale {U : Sq (A × Word w)} (h : Gates 3 U g a)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (l : ℕ) :
    ∃ V : Sq (A × Word (w+(l+6))), Gates 3 V (1206*(l+7)+g) (max (2*l+18) a) ∧
      ‖zeroBlock (init A 0) V - z • zeroBlock (init A 0) U‖ ≤ 1/(2:ℝ)^l := by
  obtain ⟨H,hH,hh⟩ := scalar_register l hz
  obtain ⟨V,hV,e⟩ := rescale_by_register h hH
  refine ⟨V,hV,?_⟩
  rw [e, ← sub_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (zeroBlock_contract (init_iso _) h.iso)).trans hh

/-- If the supplied value z has modulus at least one half, the reciprocal
needed to calibrate the zero block lies in the closed unit disk. -/
theorem half_reciprocal {z : ℂ} (hz : 1/2 ≤ ‖z‖) :
    ‖(2*z)⁻¹‖ ≤ 1 ∧ (2*z)⁻¹*z = (2 : ℂ)⁻¹ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  constructor
  · rw [norm_inv, norm_mul]
    apply inv_le_one_of_one_le₀
    norm_num
    linarith
  · field_simp

/-- Given a gate-level unitary with block close to zF, calibrate by the
reciprocal of 2z and amplify once. The estimate includes all work qubits. -/
theorem calibrate_gates {U : Sq (A × Word w)} {F : Sq A} {z : ℂ} {δ : ℝ}
    (hU : Gates 3 U g a) (hF : IsIso F) (hz : 1/2 ≤ ‖z‖)
    (hu : ‖zeroBlock (init A 0) U - z • F‖ ≤ δ) (l : ℕ) :
    ∃ V : Sq (A × Word (w+(l+6))),
      Gates 3 V (3*(1206*(l+7)+g)+300*(w+(l+6)+1)) (max (2*l+18) a+(w+(l+6))+3) ∧
      ‖V * init A (0 : Word (w+(l+6))) - init A (0 : Word (w+(l+6))) * F‖ ^ 2 ≤ 20 * (1/(2:ℝ)^l + δ) := by
  obtain ⟨hx,he⟩ := half_reciprocal hz
  obtain ⟨W,hW,hw⟩ := complex_rescale hU hx l
  refine ⟨_,amplification_cost hW,?_⟩
  refine (amplify_bound (init_iso _) hW.iso hF).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((2*z)⁻¹ • zeroBlock (init A 0) U) _).trans
    (add_le_add hw ?_)
  rw [← he, MulAction.mul_smul, ← smul_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hu

end UnitaryQFT


namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {w g a m : ℕ}

/-- The paper's calibration using an approximation t to z. The circuit
depends on t and U alone. Every target compatible with the supplied
approximation satisfies the same estimate, even at small m. -/
theorem calibration_from_estimate {U : Sq (A × Word w)} (hU : Gates 3 U g a) (m : ℕ) (t : ℂ) :
    ∃ W : Sq (A × Word (w+m)),
      Gates 3 W (3*(302*(m+1)+g)+300*(w+m+1)) (max (m+3) a+(w+m)+3) ∧
      ∀ {F : Sq A} {z : ℂ} {δ : ℝ}, IsIso F → ‖zeroBlock (init A 0) U - z • F‖ ≤ δ →
        72/100 ≤ ‖z‖ → ‖z-t‖ ≤ 1/(2:ℝ)^m →
        ‖W * init A (0 : Word (w+m)) - init A (0 : Word (w+m)) * F‖ ≤
          20 * Real.sqrt (δ + 1/(2:ℝ)^m) := by
  by_cases h : 71/100 ≤ ‖t‖ ∧ 100 ≤ (2:ℕ)^m
  · obtain ⟨H,hH,hh⟩ := rounded_register m (reciprocal_in_diamond h.1).1
    obtain ⟨V,hV,hv⟩ := rescale_by_register hU hH
    refine ⟨_, amplification_cost hV, ?_⟩
    intro F z δ hF hu hz ht
    have hδ := (norm_nonneg _).trans hu
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (amplify_bound (init_iso _) hV.iso hF).trans ?_
    rw [hv, hh]
    have he := calibrated_block_error (init_iso _) hU.iso hF hu hz (by simpa using ht) h.2
    push_cast at he
    simp only [div_eq_mul_inv] at he ⊢
    linarith [show (0:ℝ) ≤ ((2:ℝ)^m)⁻¹ by positivity]
  · refine ⟨1, Gates.skip.mono (Nat.zero_le _) (Nat.zero_le _), ?_⟩
    intro F z δ hF hu hz ht
    have hδ := (norm_nonneg _).trans hu
    have hd : (1:ℝ)/100 ≤ 1/2^m := by
      by_cases large : 100 ≤ (2:ℕ)^m
      · have ht' : ¬ 71/100 ≤ ‖t‖ := fun ht' => h ⟨ht',large⟩
        linarith [norm_sub_norm_le z t]
      · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_of_not_ge large)
    rw [Matrix.one_mul]
    have hJ : IsIso (init A (0 : Word (w+m))) := init_iso _
    refine (norm_sub_le _ _).trans ((add_le_add (iso_op_le hJ) (iso_op_le (hJ.mul hF))).trans ?_)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith

end UnitaryQFT
