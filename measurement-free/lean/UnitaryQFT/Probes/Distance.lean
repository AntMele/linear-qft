import UnitaryQFT.Grouped.Error
import UnitaryQFT.Tiles.Finish

/-! The exponent is the distance between two bit positions plus one. We compute its natural-number value even for labels that will later be rejected. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Probes

open BitPairs BitPlans BitPlans.Code Order Routing
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


theorem difference (i z : Word p) :
    (if decide (z.val < i.val) then (0 : Word (p+3))
      else ((↑z.val + 1)-↑i.val)) = (↑(exponent i.val z.val) : Word (p+3)) := by
  by_cases h : z.val < i.val
  · rw [if_pos (decide_eq_true h),exponent,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  · rw [if_neg (mt of_decide_eq_true h),exponent,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]

def distanceCode (p : ℕ) :
    Code (fun x : Label p => (↑(distance x) : Word (p+3))) (26000*(p+1)) := by
  let z := Wires.root (Label p)
  let cmp := ((z.snd.fst.pair z.fst).read (joinOrder (wordOrder p) (wordOrder p))).thenDo
    (joinOrder (wordOrder p) (wordOrder p)) (before p)
  let i := z.fst.project (wordOrder p) (liftWidth p (p+3))
  let j := z.snd.fst.project (wordOrder p) (liftWidth p (p+3))
  let v := (j.plus (number 1 (p+3) (Label p))).minus i
  refine ((selectBy (wordOrder (p+3)) cmp (number 0 (p+3) (Label p)) v).same ?_).weaken (by omega)
  intro x
  simpa only [Nat.cast_zero,Nat.cast_one] using difference x.1 x.2.1

theorem distance_le (x : Label p) : distance x ≤ 2^p := by
  unfold distance exponent
  have := ZMod.val_lt x.2.1
  omega

theorem distance_val (x : Label p) :
    (↑(distance x) : Word (p+3)).val = distance x := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (distance_le x).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

def localCode (p F : ℕ) (short : Bool) :
    Code (fun x : Label p => decide (distance x ≤ F) == short) (200000*(p+1)) := by
  let h := (distanceCode p).thenDo (wordOrder (p+3)) (leConst (p+3) F)
  cases short
  · exact (h.inv.same (by intro x;rw [distance_val];simp)).weaken (by omega)
  · exact (h.same (by intro x;rw [distance_val];simp)).weaken (by omega)

end Probes

end UnitaryQFT.Preprocessing.Wired
