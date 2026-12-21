import UnitaryQFT.Quantum.ShiftCalibration
import UnitaryQFT.Circuit.Padding
import LinearQFT.Compiler.Rounding

/-! Gate counts for the last calibration in Section IV.
The scalar in this application is positive real. Two signs suffice,
so the selector can be implemented with a single threshold. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit LinearQFT.Compiler
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {m w g a : ℕ}

theorem threshold {t : ℕ} (ht : t ≤ 2^m) :
    Phase 3 (Sign.flip (w := m) t) (100*(m+1)) (m+3) := by
  have hc := ((Phase.single (1 : Word 1) (by decide : 1 ≤ 3)).right (Word m)).through
    (Sign.add_cost m t)
  apply ((Sign.clean hc).mono (by rw [width_bool]; omega) (by rw [width_bool]; omega)).change
  intro x
  change (if (Sign.add t (x,zeros Bool)).2 then χ (1 : Word 1) else 1) = Sign.flip t x
  rw [zeros_bool, Sign.add_bit t ht, minus_one]
  by_cases h : x.val < t <;> simp [Sign.flip, h, not_le, le_of_not_gt]

theorem sign_register (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ V : Sq (Word m), Gates 3 V (102*(m+1)) (m+3) ∧
      ‖V 0 0 - (x:ℂ)‖ ≤ 2/(2:ℝ)^m := by
  obtain ⟨H,hH,hh⟩ := plus_cost (P := 3) m
  rw [zeros_word, mul_basis] at hh
  have he (j : Word m) : H j 0 = sc m := congrFun hh j
  obtain ⟨ht,hd⟩ := Sign.rounded hx m
  have hc := (hH.adjoint.mul ((threshold ht).gate.mul hH)).mono
    (by omega : m+(100*(m+1)+m) ≤ 102*(m+1)) (by omega : max 0 (max (m+3) 0) ≤ m+3)
  refine ⟨_,hc,?_⟩
  have ha : (Hᴴ * (diagonal (Sign.flip (w := m) (Sign.round m x)) * H)) 0 0 =
      (Sign.estimate m (Sign.round m x) : ℂ) := by
    rw [Matrix.mul_apply]
    have hstar : star (sc m) = sc m := by simp [sc]
    simp only [diagonal_mul, conjTranspose_apply, he, hstar, ← Finset.mul_sum,
      ← Finset.sum_mul, Sign.flip_sum ht]
    rw [mul_comm _ (sc m), ← mul_assoc, sc_mul]
    field_simp
  rw [ha, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hd

/-- A reflection about the clean subspace and its negative.
Both signs are needed to obtain the prescribed global phase. -/
theorem reflection_cost (A : Type) [Reg A] [Fintype A] [DecidableEq A] (w : ℕ) :
    let J := init A (0 : Word w)
    Gates 3 (-flipZero J) (100*(w+1)) (w+3) ∧
    Gates 3 (flipZero J) (200*(w+1)) (w+3) := by
  let J := init A (0 : Word w)
  have he : Gates 3 (-flipZero J) (100*(w+1)) (w+3) := by
    apply ((threshold (t := 1) (m := w) (Nat.one_le_pow _ _ (by decide))).right A).gate.congr
    ext ⟨i,u⟩ ⟨j,v⟩
    have hu : u.val < 1 ↔ u = 0 := by simp [Nat.lt_one_iff]
    by_cases hij : i = j <;> by_cases huv : u = v <;> by_cases hz : u = 0 <;>
      simp_all [J, flipZero, init, appendKet, Matrix.mul_apply, Sign.flip,
        apply_ite (starRingEnd ℂ), mul_ite] <;> norm_num
    exact Ne.symm huv
  refine ⟨he,?_⟩
  have hneg : Gates 3 (-(1 : Sq (A × Word w))) (100*(w+1)) (w+3) := by
    apply ((threshold (t := 0) (m := w) (Nat.zero_le _)).right A).gate.congr
    ext i j
    by_cases h : i = j <;> simp [h, Sign.flip]
  simpa only [neg_mul_neg, Matrix.one_mul, max_self, ← add_mul, show 100 + 100 = 200 by rfl]
    using hneg.mul he

theorem amplification_cost {U : Sq (A × Word w)} (h : Gates 3 U g a) :
    Gates 3 (amplify (init A (0 : Word w)) U) (3*g + 300*(w+1)) (a+w+3) := by
  obtain ⟨h₁,h₂⟩ := reflection_cost A w
  have hc := (((h.mul h₁).mul h.adjoint).mul h₂).mul h
  simp only [Matrix.mul_neg, Matrix.neg_mul] at hc
  exact hc.mono (by omega) (by omega)


def signLayout (A : Type) (w m : ℕ) : A × Word (w+m) ≃ (A × Word w) × Word m :=
  ((Equiv.refl A).prodCongr (joinEquiv w m).symm).trans (Equiv.prodAssoc _ _ _).symm

theorem sign_wire (A : Type) [Reg A] (w m : ℕ) : Wiring (signLayout A w m) :=
  ((Wiring.refl _).prod (Wiring.join w m).symm).trans (Wiring.assoc _ _ _).symm

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem sign_zero (x : A) (w m : ℕ) : signLayout A w m (x,0) = ((x,0),0) := by
  have hz : (joinEquiv w m).symm 0 = (0,0) := by
    apply (joinEquiv w m).injective
    rw [Equiv.apply_symm_apply]
    apply ZMod.val_injective
    simp
  simp [signLayout,hz]

omit [Reg A] in
theorem read_block {B : Type} [Fintype B] [DecidableEq B]
    (U : Sq (A × B)) (z : B) (i j : A) : zeroBlock (init A z) U i j = U (i,z) (j,z) := by
  simp [zeroBlock, init, appendKet, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]

/-- Pack the new sign register with the original work qubits. -/
theorem rescale {U : Sq (A × Word w)} (h : Gates 3 U g a)
    {x : ℝ} (hx : |x| ≤ 1) (m : ℕ) :
    ∃ V : Sq (A × Word (w+m)), Gates 3 V (102*(m+1)+g) (max (m+3) a) ∧
      ‖zeroBlock (init A 0) V - (x:ℂ) • zeroBlock (init A 0) U‖ ≤ 2/(2:ℝ)^m := by
  obtain ⟨H,hH,hh⟩ := sign_register m hx
  have hc := (((hH.right _).mul (h.left (Word m))).view (sign_wire A w m))
  refine ⟨_,hc,?_⟩
  have he : zeroBlock (init A (0 : Word (w+m)))
      ((onRight (A × Word w) H * onLeft U (Word m)).submatrix (signLayout A w m)
        (signLayout A w m)) = H 0 0 • zeroBlock (init A (0 : Word w)) U := by
    ext i j
    rw [read_block, submatrix_apply, sign_zero, sign_zero, separate_entry, smul_apply,
      read_block, smul_eq_mul, mul_comm]
  rw [he, ← sub_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (zeroBlock_contract (init_iso _) h.iso)).trans hh

/-- Fixed reciprocal for the final positive scalar (7/8)(63/64)³. -/
def factor : ℝ := ((2:ℝ) * (7/8 * (63/64)^3))⁻¹

theorem factor_small : |factor| ≤ 1 := by norm_num [factor]
theorem factor_exact : (factor:ℂ) * targetScale = (2:ℂ)⁻¹ := by
  norm_num [factor, targetScale, targetOverlap]

omit [Reg A] in
theorem half_error {U : Sq (A × Word w)} {V : Sq (A × Word (w+m))} {F : Sq A}
    (hu : ‖zeroBlock (init A 0) U - targetScale • F‖ ≤ 1 / (2:ℝ)^m)
    (hv : ‖zeroBlock (init A 0) V - (factor:ℂ) • zeroBlock (init A 0) U‖ ≤ 2 / (2:ℝ)^m) :
    ‖zeroBlock (init A 0) V - (2:ℂ)⁻¹ • F‖ ≤ 3 / (2:ℝ)^m := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((factor:ℂ) • zeroBlock (init A 0) U) _).trans ?_
  rw [← factor_exact, MulAction.mul_smul, ← smul_sub, norm_smul, Complex.norm_real,Real.norm_eq_abs]
  have h := (mul_le_of_le_one_left (norm_nonneg _) factor_small).trans hu
  exact (add_le_add hv h).trans_eq (by ring)

end UnitaryQFT
