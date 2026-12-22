import UnitaryQFT.Banks.Pad
import UnitaryQFT.Synthesis.ScalarBatch

/-! The second bank uses the next control word and a zero in the last position. Both banks clear the low bits before forming the product. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Banks

open Twirl Layer Outer Calibration Words WordLayers
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}

open Shifts
abbrev Twin (q k : ℕ) := W q k × W q k


def upper (q : ℕ) : Read (Word q) (Word q) :=
  fun i => if q/2 ≤ i.val then .inr i else .inl false

theorem upper_ok (q : ℕ) : Reads (upper q) (clearLow (q:=q)) := by
  intro x i
  change (clearLow x).val.testBit i.val = _
  rw [clearLow_val, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h : q/2 ≤ i.val
  · rw [Nat.sub_add_cancel h,upper,if_pos h,decide_eq_true h,Bool.true_and]
    rfl
  · rw [upper,if_neg h,decide_eq_false h,Bool.false_and]
    rfl

def successor (q k : ℕ) : Read (W q k) (W q k) := fun j =>
  if h : j.1.val+1 < k+1 then .inr (⟨j.1.val+1,h⟩,j.2) else .inl false

theorem successor_ok (q k : ℕ) : Reads (successor q k) (nextWord (q:=q) (k:=k)) := by
  rintro x ⟨i,j⟩
  rw [at_array,nextWord]
  by_cases h : i.val+1 < k+1
  · simp only [successor,dif_pos h]
    rfl
  · simp only [successor,dif_neg h]
    exact bit_zero _

def widen (r q : ℕ) : Read (Rows r q) (Rows r (2*q)) :=
  arrayRead fun i => access (itemRead i) (Order.resize q (2*q))

def preparePins (q k : ℕ) (t : Read (W q k) (W q k)) : Read (Twin q k) (Args q (k+1)) :=
  bothReads (access leftRead (widen (k+1) q))
    (access rightRead (access t (arrayRead fun i => access (itemRead i)
      (access (upper q) (Order.resize q (2*q))))))

theorem prepare_ok {t : Read (W q k) (W q k)} {f : W q k → W q k} (h : Reads t f) :
    Reads (preparePins q k t) (inputs f) := by
  have he := Order.widened q (2*q)
  exact Reads.both
    ((reads_array fun i => he.comp (reads_item i (Word q))).comp (reads_left _ _))
    (((reads_array fun i => (he.comp (upper_ok q)).comp (reads_item i (Word q))).comp h).comp
      (reads_right _ _))

def extendRows (r m q : ℕ) : Read (Rows r q) (Rows m q) := fun j =>
  if h : j.1.val < r then .inr (⟨j.1.val,h⟩,j.2) else .inl false

theorem extend_ok (r m q : ℕ) :
    Reads (extendRows r m q) (Dyadic.zeroPad (r:=r) (q:=q) m) := by
  rintro x ⟨i,j⟩
  rw [at_array,Dyadic.zeroPad]
  by_cases h : i.val < r
  · simp only [extendRows,dif_pos h]
    rfl
  · simp only [extendRows,dif_neg h]
    exact bit_zero _

def double (r m q : ℕ) : Read (Args q r) (Args q m) :=
  bothReads (access leftRead (extendRows r m (2*q)))
    (access rightRead (extendRows r m (2*q)))

theorem double_ok (r m q : ℕ) :
    Reads (double r m q) (Dyadic.padPairs (r:=r) (q:=q) m) :=
  ((extend_ok r m (2*q)).comp (reads_left _ _)).both
    ((extend_ok r m (2*q)).comp (reads_right _ _))

theorem diagonal_eq (he : q/2+q/2 = q) (f : W q k → W q k) :
    diagonal (fun z => Batch.ideal (Dyadic.padPairs (2*(k+1)) (inputs f z))) = phases f := by
  rw [phases_eq he,Dyadic.padPairs_eq (show k+1 ≤ 2*(k+1) by omega)]
  simp [pull,products]

end Banks

end UnitaryQFT.Preprocessing.Wired
