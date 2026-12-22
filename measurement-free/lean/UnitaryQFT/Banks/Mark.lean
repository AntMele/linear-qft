import UnitaryQFT.Banks.Scan

/-! Copy the high bits before and after the first scan. Projecting the flags onto zero keeps the paths on which these bits agree. -/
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


variable {c : Circuit (W q k)} {v : Products q k e j}


def flags (q k : ℕ) : Pos (Flags q k) ≃ Fin (k*(q/2)) := finProdFinEquiv

def tagPins (q k : ℕ) : Read (Pairs q k) (Flags q k) := fun j =>
  .inr (j.1.succ, .inl ⟨j.2.val + q/2, by have := j.2.isLt; omega⟩)

theorem tag_ok (q k : ℕ) : Reads (tagPins q k) tag := by
  rintro x ⟨i,j⟩
  change (BitVec.ofNat (q/2) (high (x i.succ).1)).getLsbD j.val =
    (x i.succ).1.val.testBit (j.val + q/2)
  rw [BitVec.getLsbD_ofNat,high,Nat.testBit_div_two_pow,decide_eq_true j.isLt,Bool.true_and]

def mark (q k : ℕ) := copy (flags q k) (tagPins q k)

theorem mark_ok (q k : ℕ) : Has (mark q k) (move (xorTag q k)) := by
  convert (tag_ok q k).copy (flags q k) using 1
  apply congrArg move
  funext z
  refine Prod.ext rfl ?_
  apply bit_ext
  rintro ⟨i,j⟩
  rw [xorSubset_bit, if_pos (Finset.mem_univ _)]
  exact BitVec.getLsbD_xor

def firstBank (c : Circuit (W q k)) (v : Products q k e j) :=
  seq (seq (mark q k) (left (oddAt c v) (Flags q k))) (mark q k)

theorem first_ok (he : q/2+q/2 = q) (hc : Close c (transforms q k) d) (v : Products q k e j) :
    Close (firstBank c v) (markedOdd q k) (d+e+d) := by
  have ht := Layer.exact (mark_ok q k)
  have hi : IsIso (move (xorTag q k)) := perm_iso _
  have hx := (ht.seq ((odd_ok he hc v).left (Flags q k)) (iso_op_le hi)).seq ht
    (iso_op_le (((odd_layer_iso q k).onLeft _).mul hi))
  rw [zero_add,add_zero] at hx
  convert hx using 1
  ext x y
  rw [move_perm,perm_mul,←move_perm,move_col]
  rfl

def both (c : Circuit (W q k)) (v : Products q k e j) : Circuit (Pairs q k) :=
  hide (flags q k) (seq (firstBank c v) (left (seq (evenAt c v) (finish c)) _))

theorem both_ok (he : q/2+q/2 = q) (hc : Close c (transforms q k) d) (v : Products q k e j) :
    Close (both c v) (zeroBlock (init (Pairs q k) (0 : Flags q k)) (withFlags q k))
      (6*d+2*e) := by
  have hi : IsIso (markedOdd q k) := ((odd_layer_iso q k).onLeft (Flags q k)).coords _ _
  have hu := (even_ok he hc v).seq (finish_ok hc) (iso_op_le (even_layer_iso q k))
  have hf := ((first_ok he hc v).seq (hu.left (Flags q k)) (iso_op_le hi)).hide (flags q k)
  rw [flags_zero] at hf
  exact hf.mono (by linarith)

theorem both_size (hc : Size c g) (v : Products q k e j) :
    Size (both c v) (18*g+2*j+405*(q*(2*(k+1)))) := by
  have ht : Size (mark q k) (6*(k*(q/2))) := copy_size _ _
  have hu : Size (oddAt c v) (scanCost q k g j) := (step_size hc v _).view _
  have hv : Size (evenAt c v) (scanCost q k g j) := (step_size hc v _).view _
  have hf : Size (finish c) (g+g) := ((hc.left _).seq ((hc.left _).view _)).view _
  refine ((((ht.seq (hu.left _)).seq ht).seq ((hv.seq hf).left _)).hide _).mono ?_
  have hi : k*(q/2) ≤ q*(2*(k+1)) := by
    rw [mul_comm k]
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold scanCost
  omega

end Banks

end UnitaryQFT.Preprocessing.Wired
