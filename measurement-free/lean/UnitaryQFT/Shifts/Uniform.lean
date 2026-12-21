import UnitaryQFT.Shifts.Sandwich

/-!
Prepare the two shifts by Hadamards and undo their preparation coherently.
The zero block on the shift wires is the average, even if the core has
work registers that are retained until a later step.
-/

noncomputable section
namespace UnitaryQFT.Shifts
open LinearQFT LinearQFT.Circuit Matrix Finset

def wordHadamards (P : ℕ) : Sq (Word P) :=
  (parallel (fun _ : Fin P => hadamard)).submatrix (bitsEquiv P) (bitsEquiv P)

theorem wordHadamards_gates (P : ℕ) : Gates 3 (wordHadamards P) P 0 := by
  have h := (Gates.array (P := 3) (fun _ : Fin P => hadamard) (fun _ => Gates.H)).view
    (word_wire P)
  rw [mul_one] at h
  exact h

theorem wordHadamards_apply (P : ℕ) : wordHadamards P *ᵥ basis 0 = plus P := by
  funext x
  rw [mul_basis]
  change ∏ i : Fin P, hadamard (bit x i) (bit (0 : Word P) i) = sc P
  simp [LinearQFT.hadamard, sc_digits P]

def mix (P : ℕ) : Sq (Shift P) :=
  onRight (Word P) (wordHadamards P) * onLeft (wordHadamards P) (Word P)

theorem mix_gates (P : ℕ) : Gates 3 (mix P) (2 * P) 0 := by
  rw [two_mul]
  exact ((wordHadamards_gates P).right _).mul ((wordHadamards_gates P).left _)

theorem mix_apply (P : ℕ) : mix P *ᵥ basis (0,0) = uniformShifts P := by
  rw [mix, basis_pair, ← mulVec_mulVec, left_product, right_product,
    wordHadamards_apply]
  rfl

variable {P g a d b : ℕ} {A B : Type} [Fintype B] [DecidableEq B]

theorem mix_init (B : Type) [Fintype B] [DecidableEq B] (P : ℕ) :
    onRight B (mix P) * init B ((0,0) : Shift P) = appendKet B (uniformShifts P) := by
  have e : init B ((0,0) : Shift P) = move (fun z : B => (z,(0,0))) := by
    simpa [zeroIn, init] using (zero_move (A := B) (B := Shift P))
  rw [e]
  ext ⟨y,i⟩ x
  rw [move_col, onRight_apply, appendKet, of_apply, ← mix_apply, mul_basis]

/-- A single circuit with the two shift registers initialized to zero. -/
def coherent (U : Shift P → Sq B) : Sq (B × Shift P) :=
  (onRight B (mix P))ᴴ * multiplex U * onRight B (mix P)

theorem coherent_gates [Reg B] {U : Shift P → Sq B} (h : Gates 3 (multiplex U) g a) :
    Gates 3 (coherent U) (g + 4*P) a := by
  have hm := (mix_gates P).right B
  exact ((hm.adjoint.mul h).mul hm).mono (by omega) (by omega)

theorem coherent_block (J : Op A B) (U : Shift P → Sq B) :
    zeroBlock (init B ((0,0) : Shift P) * J) (coherent U) =
      zeroBlock (appendWork J (uniformShifts P)) (multiplex U) := by
  rw [zeroBlock, coherent, zeroBlock, appendWork, ← mix_init, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem coherent_sum (J : Op A B) (U : Shift P → Sq B) :
    zeroBlock (init B ((0,0) : Shift P) * J) (coherent U) =
      ∑ i, (↑(‖uniformShifts P i‖ ^ 2) : ℂ) • zeroBlock J (U i) := by
  rw [coherent_block, coherent_average]

theorem coherent_shifted_gates [Reg B] {U : Sq (Word P × B)} (hu : Gates 3 U g a) :
    Gates 3 (coherent (shifted U)) (g + 88*P + 2) (max a 1) :=
  (coherent_gates (shifted_gates hu)).mono (by omega) le_rfl

theorem coherent_sandwich_gates [Reg B] {Φ : Angle P} {U : Sq (Word P × B)}
    (hu : Gates 3 U g a) (hφ : Gates 3 (phasePair Φ) d b) :
    Gates 3 (coherent (Taylor.sandwich Φ U)) (g + 2*d + 88*P + 2) (max a (max b 1)) :=
  (coherent_gates (sandwich_gates hu hφ)).mono (by omega) le_rfl

/-- In particular, compressing the core ancillas and both shift registers
gives the mean of the local parts used in the Taylor construction. -/
theorem coherent_sandwich_block (Φ : Angle P) (U : Sq (Word P × B)) (z : B) :
    zeroBlock (init (Word P × B) ((0,0) : Shift P) * init (Word P) z)
      (coherent (Taylor.sandwich Φ U)) =
      ∑ i, (↑(‖uniformShifts P i‖ ^ 2) : ℂ) •
        Taylor.localPart Φ (zeroBlock (init (Word P) z) U) i := by
  rw [coherent_sum]
  simp only [Taylor.sandwich_block]

end UnitaryQFT.Shifts
