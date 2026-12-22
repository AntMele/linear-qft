import UnitaryQFT.Tiles.Valid

/-! Compute both inputs to the product phase. Inactive rows have exponent zero, so they contribute the identity. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}

open Crossing Sampling BitPlans.Code Routing Inverse
variable [Reg A] [Fintype A] [DecidableEq A]

def translate (q w a b : ℕ) :
    Code (fun z : Word q => (↑(z.val/2^a * 2^b:ℕ) : Word w)) (6*w) := by
  let r : Read (Word q) (Word w) := fun j =>
    if b ≤ j.val then Inner.address q (j.val-b+a) else .inl false
  apply Code.read (r:=r) _ (wordOrder w)
  intro x j
  change Fin w at j
  rw [at_word,bit_cast _ j.isLt,Nat.testBit_mul_two_pow,Nat.testBit_div_two_pow]
  by_cases hj : b ≤ j.val
  · simpa only [r,if_pos hj,decide_eq_true hj,Bool.true_and] using Inner.address_read x (j.val-b+a)
  · simp [hj,r]

def minusCode (tail : Bool) (z : Wires A (Tap p q)) :
    Code (fun x => minus tail (z.get x)) (7*p+34000*(p+1)+110) := by
  exact (((fixed (!tail) A).meet (isSmall z.fst.snd).inv).meet z.snd.fst.flag).weaken (by omega)

def firstCode (h : Shape p q b) (z : Wires A (Point p q)) :
    Code (fun x => (power (clip (z.get x)) 0).1) (295000*q) := by
  let a := z.fst.project (wordOrder q) (translate q (2*q) (q/2) (q/2))
  let v := (residueCode h z).thenDo (wordOrder q) (translate q (2*q) 0 q)
  refine ((a.minus v).same (v:=fun x => (power (clip (z.get x)) 0).1) ?_).weaken ?_
  · intro x
    simp only [residue_val h,pow_zero,Nat.div_one];rfl
  · have := h.room;omega

def keyCode (h : Shape p q b) (tail : Bool) (z : Wires A (Tap p q)) :
    Code (fun x => key tail (z.get x)) (510000*q) := by
  let u := z.fst.snd
  let a := (clippedCode h u z.snd.snd.snd).thenDo (wordOrder q) (liftWidth q (2*q))
  let v := Order.selectBy (wordOrder (2*q)) (minusCode tail z)
    (constant A (2*q) (2^q)) (constant A (2*q) 0)
  let c := Order.selectBy (wordOrder (2*q)) z.fst.fst.flag (a.plus v) (constant A (2*q) 0)
  refine (((firstCode h u).both c).same (v:=fun x => key tail (z.get x)) ?_).weaken ?_
  · intro x
    apply Prod.ext
    · rfl
    change (if (z.get x).1.1 then (↑(↑(shorter (z.get x).1.2 (z.get x).2.2.2) : Word q).val : Word (2*q)) +
      (if minus tail (z.get x) then (↑(2^q:ℕ) : Word (2*q)) else ↑(0:ℕ)) else ↑(0:ℕ)) = _
    rw [shorter_val]
    cases ha : (z.get x).1.1 <;>
      cases hv : minus tail (z.get x) <;>
      simp [key,power,ha,hv]
  · have := h.room;omega

def passCode (h : Shape p q b) (tail : Bool) (z : Wires A (Tap p q)) :
    Code (fun x => pass tail (z.get x)) (800000*q) := by
  let u := z.fst.snd
  let a := (fixed (!tail) A).meet (isSmall u).inv
  let v := Order.earlier (clippedCode h u z.snd.snd.snd) (clippedCode h u z.snd.snd.fst)
  let s := (validCode h u).meet ((fixed tail A).meet (isSmall u)).inv
  refine ((z.fst.fst.flag.inv.disj (s.meet (a.inv.disj v))).same
    (v:=fun x => pass tail (z.get x)) ?_).weaken ?_
  · intro x;simp only [shorter_val];rfl
  · have := h.room;omega

end Tiles

end UnitaryQFT.Preprocessing.Wired
