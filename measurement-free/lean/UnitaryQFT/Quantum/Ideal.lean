import UnitaryQFT.Fourier.IdealCalibration
import UnitaryQFT.Quantum.BitExpansion

/-! Connect the comparison circuit to the concrete bit tests, the truncated
Taylor series, coherent averaging and calibration. This theorem concerns
ideal unitary operations and imposes no finite-gate cost bound. -/

noncomputable section
namespace UnitaryQFT.Taylor
open Matrix LinearQFT
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000

variable {q r k : ℕ} {B : Type} [Fintype B] [DecidableEq B]

private instance indexEq (q r : ℕ) : DecidableEq (ResidualIndex q r) := inferInstance

private instance indexFin (q r : ℕ) : Fintype (ResidualIndex q r) := inferInstance

def order (q r : ℕ) := degree q r (Nat.clog 2 (2*(q*r)))

variable {P : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def ShiftTests.block (T : ShiftTests P D) (Φ : Angle P) (U : Sq (Word P × B))
    (d : ℕ) (z : B) :=
  zeroBlock (appendWork (T.start d z) (uniformShifts P)) (multiplex (T.units Φ U d))

def ShiftTests.atScale (T : ShiftTests P D) (Φ : Angle P) (U : Sq (Word P × B)) (z : B)
    (d : ℕ) (t : ℂ) : Process (Word P) (Word P) :=
  let K := appendWork (T.start d z) (uniformShifts P)
  let L := withPhaseRegister K (2 ^ P)
  let W := calibrated K (multiplex (T.units Φ U d)) (2 ^ P) t
  let erase := (readRight (Aux P B D d × Shift P) (Fin (2 ^ P))).seq
    ((readRight (Aux P B D d) (Shift P)).seq (eraseTests P B D d))
  (Process.single (W * L)).seq erase

theorem ShiftTests.atScale_error (T : ShiftTests P D) (Φ : Angle P) {U : Sq (Word P × B)} (z : B)
    (d : ℕ) (t : ℂ) (hu : IsIso U) (small : ∑ i, ‖T.coeff i‖ ≤ 1 / 8)
    (ht : 72/100 ≤ ‖t‖) (err : ‖T.block Φ U d z - t • qft P‖ ≤ 1 / 2^P) :
    (T.atScale Φ U z d t).TP ∧
    Process.diamond (T.atScale Φ U z d t) (fourierChannel P) ≤ 40 * Real.sqrt (2 / 2^P) := by
  have hj : IsIso (T.start d z) := (T.atShift (0,0)).embedding_iso d z small
  have hk := appendWork_iso hj (shifts_len P)
  have hn : 0 < 2 ^ P := by positivity
  have hl := withPhaseRegister_iso hk hn
  have hm : IsIso (multiplex (T.units Φ U d)) :=
    multiplex_iso fun i => (T.atShift i).oracle_iso d (sandwich_iso Φ hu i)
  have hw := calibrated_iso hk hm hn t
  have hd := (T.start_discards d z small).append (shifts_len P)
  refine ⟨(Process.TP.single (hw.mul hl)).seq (readRight_tp.seq hd.tp), ?_⟩
  have hc := calibration_diamond (m := P) (t := t) hd hk hm (qft_iso P) err ht
    (by rw [sub_self,norm_zero]; positivity)
  have he : (1:ℝ)/2^P + 1/2^P = 2/2^P := by ring
  exact hc.trans_eq (by rw [he])

/-- The actual compressed average, before removing its scalar. -/
def averaged (q r : ℕ) (U : Sq (Word (q*r) × B)) (z : B) :=
  (residualTests q r).block (near q r) U (order q r) z

theorem tests_error (even : q/2 + q/2 = q) (hp : 0 < q*r)
    (hq : 256 * Nat.clog 2 (2*(q*r)) ≤ q)
    {U : Sq (Word (q*r) × B)} (hu : IsIso U) (z : B) (i : Shift (q*r)) :
    let T := residualTests q r
    ‖zeroBlock (T.start (order q r) z) (T.units (near q r) U (order q r) i) -
      correctedTerm (near q r) (residual q r) (zeroBlock (init (Word (q*r)) z) U) i‖ ≤
      1 / 2^(q*r) := by
  obtain ⟨small,tail⟩ := prescribed_tail hp hq
  dsimp only
  rw [ShiftTests.units_block _ _ _ _ _ _ _ (residual_generator i)]
  exact (approximation_error even small (zeroBlock_contract (init_iso z) hu) _ i).trans tail

theorem averaged_error (even : q/2 + q/2 = q) (hp : 0 < q*r)
    (hq : 256 * Nat.clog 2 (2*(q*r)) ≤ q)
    {U : Sq (Word (q*r) × B)} (hu : IsIso U) (z : B) :
    ‖averaged q r U z - (7/8:ℂ) • shiftAverage (near q r) (residual q r)
      (zeroBlock (init (Word (q*r)) z) U)‖ ≤ 1 / 2^(q*r) :=
  shift_average_error (tests_error even hp hq hu z)

/-- The ideal word circuit uses the exact overlap of the comparison block. -/
def idealChannel (q k : ℕ) : Process (Register q k) (Register q k) :=
  let r := 2*(k+1)
  (residualTests q r).atScale (near q r) (comparisonUnitary q k) 0 (order q r) (wordScale q k)

/-- All word gates and state preparations are ideal. -/
theorem ideal_accuracy (even : q/2 + q/2 = q) (hq : 0 < q)
    (width : 256 * Nat.clog 2 (2*(q*(2*(k+1)))) ≤ q) :
    let P := q*(2*(k+1))
    (idealChannel q k).TP ∧
    Process.diamond (idealChannel q k) (fourierChannel P) ≤ 40 * Real.sqrt (2 / 2^P) := by
  have hp : 0 < q*(2*(k+1)) := by positivity
  have ht : 72/100 ≤ ‖wordScale q k‖ :=
    (ideal_word_scalar (k := k) even hq rfl width).2.2.2
  have he := averaged_error even hp width (comparison_iso q k) 0
  have hi := (ideal_comparisons q k even).2.1
  rw [init_block, hi, smul_smul] at he
  exact (residualTests q (2*(k+1))).atScale_error _ _ _ _ (comparison_iso q k)
    (residual_budget hp width even) ht he

end UnitaryQFT.Taylor
