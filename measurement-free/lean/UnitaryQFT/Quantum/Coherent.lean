import UnitaryQFT.Quantum.Calibration
import UnitaryQFT.Quantum.Composition

/-!
Section II, coherent averages and the diamond error after discarding work registers.

The index is retained in superposition throughout a controlled operation.
A fixed auxiliary vector represents the initialized register in the basis
used between state preparation and its inverse.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]

/-- A controlled unitary preserves its index. -/
def multiplex (U : I → Sq B) : Sq (B × I) :=
  Matrix.of fun y x => if y.2 = x.2 then U x.2 y.1 x.1 else 0

omit [DecidableEq B] in
theorem multiplex_vec (U : I → Sq B) (x : Ket (B × I)) (b : B) (i : I) :
    (multiplex U *ᵥ x) (b,i) = (U i *ᵥ (fun b' => x (b',i))) b := by
  simp [multiplex, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

omit [DecidableEq B] in
theorem multiplex_iso {U : I → Sq B} (hu : ∀ i, IsIso (U i)) : IsIso (multiplex U) := by
  intro x
  apply len_eq_of_sq
  rw [len_sq_fibers, len_sq_fibers x]
  simp only [multiplex_vec]
  exact sum_congr rfl fun i _ => congrArg (· ^ 2) (hu i (fun b => x (b,i)))

/-- The extra register is prepared in v. -/
def appendWork (J : Op A B) (v : Ket I) : Op A (B × I) := appendKet B v * J

omit [DecidableEq I] in
theorem appendWork_iso {J : Op A B} {v : Ket I} (hJ : IsIso J) (hv : len v = 1) :
    IsIso (appendWork J v) := (append_iso hv).mul hJ

private theorem multiplex_compress (U : I → Sq B) (v : Ket I) :
    (appendKet B v)ᴴ * multiplex U * appendKet B v =
      ∑ i, (↑(‖v i‖ ^ 2) : ℂ) • U i := by
  apply Matrix.ext_of_mulVec_single
  intro b
  rw [← mulVec_mulVec, ← mulVec_mulVec, Matrix.sum_mulVec]
  funext a
  rw [mulVec, dotProduct, Fintype.sum_prod_type, sum_comm]
  simp only [conjTranspose_apply, appendKet, of_apply, apply_ite (star : ℂ → ℂ), star_zero,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, multiplex_vec, Finset.sum_apply, smul_mulVec,
    Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl ?_
  intro i _
  have h : (fun b' => ((appendKet B v) *ᵥ Pi.single b 1) (b', i)) = v i • (Pi.single b (1 : ℂ) : Ket B) := by
    funext a
    rw [append_vec]; rfl
  change star (v i) * (U i *ᵥ (fun b' => ((appendKet B v) *ᵥ Pi.single b 1) (b', i))) a = _
  rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Complex.star_def,
    Complex.conj_mul', Complex.ofReal_pow]

omit [Fintype A] in
/-- Section II. The zero block of a controlled operation is the weighted sum of zero blocks. -/
theorem coherent_average (J : Op A B) (U : I → Sq B) (v : Ket I) :
    zeroBlock (appendWork J v) (multiplex U) =
      ∑ i, (↑(‖v i‖ ^ 2) : ℂ) • zeroBlock J (U i) := by
  rw [zeroBlock, appendWork, conjTranspose_mul, Matrix.mul_assoc Jᴴ, Matrix.mul_assoc Jᴴ,
    ← Matrix.mul_assoc _ (appendKet B v) J, multiplex_compress, Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, zeroBlock, Matrix.mul_assoc]

/-- D discards the auxiliary registers appended by J. -/
structure Discards (J : Op A B) (D : Process B A) : Prop where
  tp : D.TP
  undo : ∀ X, D.act (J * X * Jᴴ) = X

variable [DecidableEq A] {J : Op A B} {D : Process B A}

theorem init_discards (z : B) : Discards (init A z) (readRight A B) := by
  refine ⟨readRight_tp, ?_⟩
  intro X
  rw [init, append_act, discard_right _ (len_basis z)]

omit [DecidableEq A] in
theorem Discards.append (hD : Discards J D) {v : Ket I} (hv : len v = 1) :
    Discards (appendWork J v) ((readRight B I).seq D) := by
  refine ⟨readRight_tp.seq hD.tp, ?_⟩
  intro X
  rw [Process.seq_act, appendWork, conjTranspose_mul, Matrix.mul_assoc (appendKet B v) J,
    ← Matrix.mul_assoc _ Jᴴ, Matrix.mul_assoc (appendKet B v), append_act, discard_right _ hv,
    hD.undo]

omit [DecidableEq B] in
/-- Use a joint estimate before discarding any number of appended registers. -/
theorem Discards.diamond {W : Sq B} {V : Sq A} {d : ℝ} (hD : Discards J D)
    (hJ : IsIso J) (hW : IsIso W) (hV : IsIso V) (err : ‖W * J - J * V‖ ≤ d) :
    Process.diamond ((Process.single (W * J)).seq D) (Process.single V) ≤ 2 * d := by
  have hw := hW.mul hJ
  have hv := hJ.mul hV
  have hd := (norm_nonneg _).trans err
  have near := (operator_error_iff _ _ hd).mpr err
  apply (Process.diamond_le ((Process.TP.single hw).seq hD.tp) (Process.TP.single hV) _).mpr
  have h' := (Process.DiamondLE.unitaries hw hv near hd).seq
    (Process.DiamondLE.refl D) (Process.TP.single hw) hD.tp
  rw [add_zero] at h'
  refine h'.change (fun _ => rfl) ?_
  intro X
  rw [Process.seq_act, Process.single_act, Process.single_act, conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc J V, Matrix.mul_assoc J, hD.undo]

/-- The calibration lemma in diamond norm on the data, with all work registers discarded. -/
theorem calibration_diamond {m : ℕ} {U : Sq B} {V : Sq A} {z t : ℂ} {δ : ℝ}
    (hD : Discards J D) (hJ : IsIso J) (hU : IsIso U) (hV : IsIso V)
    (err : ‖zeroBlock J U - z • V‖ ≤ δ) (hz : 72 / 100 ≤ ‖z‖)
    (ht : ‖z - t‖ ≤ 1 / (2 : ℝ) ^ m) :
    let K := withPhaseRegister J (2 ^ m)
    let W := calibrated J U (2 ^ m) t
    let discard := (readRight B (Fin (2 ^ m))).seq D
    Process.diamond ((Process.single (W * K)).seq discard) (Process.single V) ≤
      40 * Real.sqrt (δ + 1 / (2 : ℝ) ^ m) := by
  obtain ⟨hK,hW,he⟩ := calibration hJ hU hV err hz ht
  have h := (hD.append (flat_len (N := 2 ^ m) (by positivity))).diamond hK hW hV he
  rw [← mul_assoc, show (2 : ℝ) * 20 = 40 by norm_num] at h
  exact h

end UnitaryQFT
