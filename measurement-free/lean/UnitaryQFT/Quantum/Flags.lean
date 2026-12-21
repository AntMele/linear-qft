import UnitaryQFT.Quantum.Taylor

/-!
Appendix K. Input and output flags for a single unconditional call.
The two tests may each test any number of bits. They set different flags
so a failed input test cannot be erased by a failed output test.
-/

noncomputable section
namespace UnitaryQFT.Taylor
open Matrix LinearQFT Finset

abbrev Flags := Bool × Bool

variable {X B I : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- A reversible toggle controlled by the value of the data register. -/
def toggle (f : X → Flags) : Equiv.Perm ((X × B) × Flags) where
  toFun := fun z => (z.1, z.2.1 ^^ (f z.1.1).1, z.2.2 ^^ (f z.1.1).2)
  invFun := fun z => (z.1, z.2.1 ^^ (f z.1.1).1, z.2.2 ^^ (f z.1.1).2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

/-- Reject input failures on flag one and output failures on flag two. -/
def flagCircuit (U : Sq (X × B)) (input output : X → Bool) : Sq ((X × B) × Flags) :=
  perm (toggle (fun x => (false, !(output x)))) * onLeft U Flags *
    perm (toggle (fun x => (!(input x), false)))

theorem flagCircuit_iso {U : Sq (X × B)} (hu : IsIso U) (input output : X → Bool) :
    IsIso (flagCircuit U input output) :=
  ((perm_iso _).mul (hu.onLeft _)).mul (perm_iso _)

private theorem right_perm {Y : Type} [Fintype Y] [DecidableEq Y]
    (M : Sq Y) (e : Equiv.Perm Y) (x y : Y) : (M * perm e) y x = M y (e x) := by
  simp [Matrix.mul_apply, perm, mul_ite]

theorem init_entry (z : B) (U : Sq (X × B)) (x y : X) :
    zeroBlock (init X z) U y x = U (y,z) (x,z) := by
  rw [zeroBlock]
  simp [Matrix.mul_apply, init, appendKet, Fintype.sum_prod_type, ite_mul, mul_ite,
    apply_ite (starRingEnd ℂ)]

/-- Work qubits and both flags are initialized to their designated basis states. -/
def flagInit (X : Type) [Fintype X] [DecidableEq X] (z : B) : Op X ((X × B) × Flags) :=
  appendWork (init X z) (basis (false,false))

theorem flagInit_iso (z : B) : IsIso (flagInit X z) :=
  appendWork_iso (init_iso z) (len_basis _)

/-- The flags implement the two projectors on opposite sides of the very same call. -/
theorem flagCircuit_block (U : Sq (X × B)) (input output : X → Bool) (z : B) :
    zeroBlock (flagInit X z) (flagCircuit U input output) =
      diagonal (fun y => if output y then 1 else 0) * zeroBlock (init X z) U *
        diagonal (fun x => if input x then 1 else 0) := by
  have nest (M : Sq ((X × B) × Flags)) : zeroBlock (flagInit X z) M =
      zeroBlock (init X z) (zeroBlock (init (X × B) (false,false)) M) := by
    simp only [flagInit, appendWork, zeroBlock, init, conjTranspose_mul, Matrix.mul_assoc]
  ext y x
  rw [nest, init_entry, init_entry, flagCircuit, right_perm, perm_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul, init_entry]
  change onLeft U Flags ((y,z),false ^^ false,false ^^ (!(output y)))
      ((x,z),false ^^ (!(input x)),false ^^ false) = _
  rw [onLeft_apply]
  cases hx : input x <;> cases hy : output y <;> simp

variable [Fintype I] [DecidableEq I]

/-- A distribution on the terms and a rejection outcome for unused weight. -/
def choices (c : I → ℂ) : Ket (Option I)
  | none => ↑(Real.sqrt (1 - ∑ i, ‖c i‖))
  | some i => ↑(Real.sqrt ‖c i‖)

omit [DecidableEq I] in
theorem choices_len {c : I → ℂ} (hc : ∑ i, ‖c i‖ ≤ 1) : len (choices c) = 1 := by
  apply (sq_eq_sq₀ (len_nonneg _) zero_le_one).mp
  rw [len_sq, Fintype.sum_option]
  simp only [choices, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (sub_nonneg.mpr hc), Real.sq_sqrt (norm_nonneg _)]
  ring

def unitPart (c : ℂ) : ℂ := if c = 0 then 1 else c / ↑‖c‖

theorem unitPart_norm (c : ℂ) : ‖unitPart c‖ = 1 := by
  unfold unitPart
  by_cases h : c = 0
  · simp [h]
  rw [if_neg h, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem unitPart_mul (c : ℂ) : ↑‖c‖ * unitPart c = c := by
  unfold unitPart
  by_cases h : c = 0
  · simp [h]
  rw [if_neg h, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

/-- Each controlled term uses the same oracle U, including the rejected choice. -/
def weightedTerm (U : Sq (X × B)) (input output : I → X → Bool) (c : I → ℂ) :
    Option I → Sq ((X × B) × Flags)
  | none => flagCircuit U (fun _ => false) (fun _ => false)
  | some i => unitPart (c i) • flagCircuit U (input i) (output i)

theorem weighted_iso {U : Sq (X × B)} (hu : IsIso U) (input output : I → X → Bool) (c : I → ℂ) :
    IsIso (multiplex (weightedTerm U input output c)) := by
  apply multiplex_iso
  rintro (_|i)
  · exact flagCircuit_iso hu _ _
  · intro x
    rw [weightedTerm, smul_mulVec, len_smul, unitPart_norm, one_mul, flagCircuit_iso hu]

/-- A weighted sum of projected terms as the zero block of an explicit larger unitary. -/
theorem weighted_block (U : Sq (X × B)) (input output : I → X → Bool) (c : I → ℂ) (z : B) :
    zeroBlock (appendWork (flagInit X z) (choices c)) (multiplex (weightedTerm U input output c)) =
      ∑ i, c i • (diagonal (fun y => if output i y then 1 else 0) *
        zeroBlock (init X z) U * diagonal (fun x => if input i x then 1 else 0)) := by
  rw [coherent_average, Fintype.sum_option, weightedTerm, flagCircuit_block]
  simp only [Bool.false_eq_true, if_false, diagonal_zero, Matrix.zero_mul, smul_zero, zero_add]
  refine sum_congr rfl ?_
  intro i _
  have hs (c : ℂ) (M : Sq ((X × B) × Flags)) :
      zeroBlock (flagInit X z) (c • M) = c • zeroBlock (flagInit X z) M := by
    rw [zeroBlock, Matrix.mul_smul, Matrix.smul_mul]; rfl
  rw [weightedTerm, hs, flagCircuit_block, smul_smul, choices, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (norm_nonneg _), unitPart_mul]

end UnitaryQFT.Taylor
