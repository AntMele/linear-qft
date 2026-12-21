import UnitaryQFT.Quantum.OracleTaylor
import UnitaryQFT.Quantum.TaylorRate

/-!
Section IV and Appendix K. Assemble the short transform, treating the
overlap circuit as a unitary oracle and the representation of the omitted
phase by Boolean tests as input. The test probabilities and phases are
ideal. The cost of implementing them over a finite gate set is separate.
-/

noncomputable section
namespace UnitaryQFT.Taylor
open Matrix LinearQFT Finset
open scoped Matrix.Norms.L2Operator

variable {P : ℕ} {B D : Type} [Fintype B] [DecidableEq B]

/-- Apply the local phases on opposite sides of U and translate its data indices. -/
def sandwich (Φ : Angle P) (U : Sq (Word P × B)) (i : Shift P) : Sq (Word P × B) :=
  diagonal (fun y => turn (-Φ i.1 (y.1-i.2))) *
    U.submatrix ((Equiv.subRight i.2).prodCongr (Equiv.refl B))
      ((Equiv.addRight i.1).prodCongr (Equiv.refl B)) *
    diagonal (fun x => turn (Φ x.1 i.2))

theorem sandwich_iso (Φ : Angle P) {U : Sq (Word P × B)} (hu : IsIso U) (i : Shift P) :
    IsIso (sandwich Φ U i) :=
  ((diagonal_iso (fun _ => norm_turn _)).mul (hu.coords _ _)).mul
    (diagonal_iso (fun _ => norm_turn _))

theorem sandwich_block (Φ : Angle P) (U : Sq (Word P × B)) (i : Shift P) (z : B) :
    zeroBlock (init (Word P) z) (sandwich Φ U i) =
      localPart Φ (zeroBlock (init (Word P) z) U) i := by
  ext y x
  rw [init_entry, sandwich, Matrix.mul_diagonal, Matrix.diagonal_mul, localPart,
    Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply, submatrix_apply, init_entry]
  rfl

/-- Only the tests depend on the shifts. The coefficient list is shared. -/
structure ShiftTests (P : ℕ) (D : Type) where
  input : Shift P → D → Word P → Bool
  output : Shift P → D → Word P → Bool
  coeff : D → ℂ

def ShiftTests.atShift (T : ShiftTests P D) (i : Shift P) : BitTests (Word P) D :=
  ⟨T.input i, T.output i, T.coeff⟩

variable [Fintype D] [DecidableEq D]

def ShiftTests.units (T : ShiftTests P D) (Φ : Angle P) (U : Sq (Word P × B)) (d : ℕ)
    (i : Shift P) := (T.atShift i).oracle d (sandwich Φ U i)

def ShiftTests.start (T : ShiftTests P D) (d : ℕ) (z : B) :=
  (T.atShift (0,0)).embedding d z

theorem ShiftTests.units_block (T : ShiftTests P D) (Φ R : Angle P) (U : Sq (Word P × B))
    (d : ℕ) (z : B) (i : Shift P) (decomp : (T.atShift i).asTests.generator = combined R i) :
    zeroBlock (T.start d z) (T.units Φ U d i) =
      approximation Φ R (zeroBlock (init (Word P) z) U) d i := by
  change zeroBlock ((T.atShift i).embedding d z) ((T.atShift i).oracle d (sandwich Φ U i)) = _
  rw [BitTests.oracle_block, sandwich_block, decomp]
  rfl

abbrev Aux (P : ℕ) (B D : Type) (d : ℕ) :=
  ((Word P × B) × Flags) × Option (Sequence D d)

def eraseTests (P : ℕ) (B D : Type) [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
    (d : ℕ) : Process (Aux P B D d) (Word P) :=
  (readRight ((Word P × B) × Flags) (Option (Sequence D d))).seq
    ((readRight (Word P × B) Flags).seq (readRight (Word P) B))

theorem ShiftTests.start_discards (T : ShiftTests P D) (d : ℕ) (z : B)
    (small : ∑ i, ‖T.coeff i‖ ≤ 1 / 8) :
    Discards (T.start d z) (eraseTests P B D d) :=
  ((init_discards (A := Word P) z).append (len_basis (false,false))).append
    (choices_len ((T.atShift (0,0)).total_weight d small))

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000

/-- All auxiliary registers are discarded after the unitary circuit. -/
def ShiftTests.channel (T : ShiftTests P D) (Φ : Angle P) (U : Sq (Word P × B)) (z : B)
    (d : ℕ) : Process (Word P) (Word P) :=
  let K := appendWork (T.start d z) (uniformShifts P)
  let L := withPhaseRegister K (2 ^ P)
  let W := calibrated K (multiplex (T.units Φ U d)) (2 ^ P) targetScale
  let erase := (readRight (Aux P B D d × Shift P) (Fin (2 ^ P))).seq
    ((readRight (Aux P B D d) (Shift P)).seq (eraseTests P B D d))
  (Process.single (W * L)).seq erase

theorem ShiftTests.channel_tp (T : ShiftTests P D) (Φ : Angle P) {U : Sq (Word P × B)} (z : B)
    (d : ℕ) (hu : IsIso U) (small : ∑ i, ‖T.coeff i‖ ≤ 1 / 8) :
    (T.channel Φ U z d).TP := by
  have hj : IsIso (T.start d z) := (T.atShift (0,0)).embedding_iso d z small
  have hk := appendWork_iso hj (shifts_len P)
  have hn : 0 < 2 ^ P := by positivity
  have hl := withPhaseRegister_iso hk hn
  have hm : IsIso (multiplex (T.units Φ U d)) :=
    multiplex_iso fun i => (T.atShift i).oracle_iso d (sandwich_iso Φ hu i)
  have hw := calibrated_iso hk hm hn targetScale
  exact (Process.TP.single (hw.mul hl)).seq
    (readRight_tp.seq (readRight_tp.seq (T.start_discards d z small).tp))

/-- The explicit channel is trace preserving and approximates the QFT.
The assumptions require only a unitary with the prescribed overlap, the
Boolean expansion of the combined residual and the coefficient budget. -/
theorem ideal_short_transform {q r k : ℕ} (T : ShiftTests (q*r) D)
    {U : Sq (Word (q*r) × B)} (z : B)
    (hk : 2*k ≤ q*r) (hp : 0 < q*r)
    (hq : 256 * Nat.clog 2 (2*(q*r)) ≤ q) (even : q/2 + q/2 = q)
    (hu : IsIso U) (small : ∑ i, ‖T.coeff i‖ ≤ 1 / 8)
    (decomp : ∀ i, (T.atShift i).asTests.generator = combined (residual q r) i)
    (overlap : ‖((retainedMatrix (near q r))ᴴ * zeroBlock (init (Word (q*r)) z) U).trace /
      (2 : ℂ) ^ (q*r) - targetOverlap‖ ≤ 1 / 2 ^ (2*k)) :
    let circuit := T.channel (near q r) U z (degree q r (Nat.clog 2 (2*(q*r))))
    circuit.TP ∧ Process.diamond circuit (fourierChannel (q*r)) ≤ 80 / 2 ^ k := by
  let d := degree q r (Nat.clog 2 (2*(q*r)))
  have hj : IsIso (T.start d z) := (T.atShift (0,0)).embedding_iso d z small
  have hi (i) : IsIso (T.units (near q r) U d i) :=
    (T.atShift i).oracle_iso d (sandwich_iso _ hu i)
  refine ⟨T.channel_tp _ _ _ hu small, ?_⟩
  refine short_transform_reduction hk hp hq even (T.start_discards d z small) hj
    (zeroBlock_contract (init_iso z) hu) hi ?_ overlap
  intro i
  rw [T.units_block _ _ _ _ _ _ (decomp i), sub_self, norm_zero]
  positivity

end UnitaryQFT.Taylor
