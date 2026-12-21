import LinearQFT.Blocks.Factorization

/-!
# Averaging over the input and output (Lemma IV.2)

All real phases in this file are measured in turns. The indices on a matrix
are output first, input second, whereas the arguments of a phase function
are input first, output second.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset
open scoped ComplexConjugate

variable {P : ℕ}

abbrev Angle (P : ℕ) := Word P → Word P → ℝ

/-- The ordered transform with the retained phase. -/
def retainedMatrix (Φ : Angle P) : Sq (Word P) :=
  Matrix.of fun y x => sc P * turn (Φ x y)

/-- The correction applied for a given input shift `a` and output shift `t`. -/
def correctedPhase (Φ R : Angle P) (x y a t : Word P) : ℂ :=
  turn (Φ x t - Φ a (y-t) + (R (x+a) (y-t) + R x t - R a (y-t)))

/-- The matrix obtained by averaging over both independent shifts. -/
def shiftAverage (Φ R : Angle P) (A : Sq (Word P)) : Sq (Word P) :=
  Matrix.of fun y x =>
    (∑ a, ∑ t, correctedPhase Φ R x y a t * A (y-t) (x+a)) / ((2:ℂ)^P)^2

/-- The modular identity immediately before Lemma IV.2. -/
theorem shift_products (x y a t : Word P) :
    x*t - a*(y-t) + (x+a)*(y-t) = x*y := by ring

/-- After inserting the omitted phases, the retained phase of the selected
entry cancels and the target phase is independent of the shifts. -/
theorem correctedPhase_eq (Φ R : Angle P)
    (split : ∀ u v, turn (Φ u v + R u v) = χ (u*v)) (x y a t : Word P) :
    correctedPhase Φ R x y a t = χ (x*y) * conj (turn (Φ (x+a) (y-t))) := by
  have neg (z : ℝ) : turn (-z) = conj (turn z) := by
    rw [turn, mul_neg, phase_neg]; rfl
  unfold correctedPhase
  rw [show Φ x t - Φ a (y-t) + (R (x+a) (y-t) + R x t - R a (y-t)) =
      ((Φ x t + R x t) + -(Φ a (y-t) + R a (y-t)) +
       (Φ (x+a) (y-t) + R (x+a) (y-t))) + -Φ (x+a) (y-t) by ring,
      turn_add, neg, turn_add, turn_add, neg, split, split, split, ← χ_sub,
      ← χ_add, shift_products]

/-- Every input-output pair occurs exactly once. -/
theorem sum_shifts (f : Word P → Word P → ℂ) (x y : Word P) :
    (∑ a, ∑ t, f (x+a) (y-t)) = ∑ u, ∑ v, f u v := by
  calc
    _ = ∑ a, ∑ v, f (x+a) v := by
      exact sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.subLeft y) (f (x+a))
    _ = _ := Equiv.sum_comp (Equiv.addLeft x) (fun u => ∑ v, f u v)

/-- The scale of the ordered transform enters the trace once. -/
theorem trace_retained (Φ : Angle P) (A : Sq (Word P)) :
    ((retainedMatrix Φ)ᴴ * A).trace =
      sc P * ∑ u, ∑ v, conj (turn (Φ u v)) * A v u := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, retainedMatrix, Matrix.of_apply, Complex.star_def,
    map_mul, conj_sc, Finset.mul_sum, mul_assoc]

/-- Lemma IV.2 as an equality of complex matrices. The single hypothesis
just decomposes the Fourier phase, with no restriction on the matrix A. -/
theorem averaging (Φ R : Angle P)
    (split : ∀ u v, turn (Φ u v + R u v) = χ (u*v)) (A : Sq (Word P)) :
    shiftAverage Φ R A = (((retainedMatrix Φ)ᴴ * A).trace / (2:ℂ)^P) • qft P := by
  ext y x
  rw [shiftAverage, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, qft_apply,
    trace_retained]
  have hs := sum_shifts (fun u v => conj (turn (Φ u v)) * A v u) x y
  simp only [correctedPhase_eq Φ R split, mul_assoc, ← Finset.mul_sum, hs]
  rw [show ((2:ℂ)^P)^2 = (2:ℂ)^P * (2:ℂ)^P by ring, div_eq_mul_inv, mul_inv,
      div_eq_mul_inv, ← sc_mul]
  ring

/-- An arbitrary retained phase, with its exact complement in turns. -/
def complement (Φ : Angle P) : Angle P :=
  fun x y => (x.val:ℝ) * y.val / 2^P - Φ x y

theorem averaging_complement (Φ : Angle P) (A : Sq (Word P)) :
    shiftAverage Φ (complement Φ) A =
      (((retainedMatrix Φ)ᴴ * A).trace / (2:ℂ)^P) • qft P := by
  apply averaging
  intro u v
  rw [complement, add_sub_cancel, ← Nat.cast_mul, ← χ_nat, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

end UnitaryQFT
