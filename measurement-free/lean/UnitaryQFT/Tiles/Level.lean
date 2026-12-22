import UnitaryQFT.Tiles.Mask
import UnitaryQFT.Tiles.Draw

/-! Read the dyadic bin and compute the number of bits in each short average. Out-of-range bin numbers are reset before reversal of the arithmetic. -/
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

structure Shape (p q b : ℕ) : Prop extends Crossing.Ready p q where
  width : 2^b = 2*q

theorem Shape.space (h : Shape p q b) : q ≤ 2^b := by rw [h.width];omega
theorem Shape.nonzero (h : Shape p q b) : 0 < q := by have := h.room;omega
theorem Shape.dim (h : Shape p q b) : b ≤ q := by
  have he := h.width
  cases b with
  | zero => omega
  | succ b =>
    rw [pow_succ] at he
    have := Nat.lt_two_pow_self (n:=b)
    omega

theorem Shape.clipped_lt (h : Shape p q b) (u : Point p q) :
    level (clip u) < 2^b := (clipped u h.nonzero).trans_le h.space

def inRange (z : Wires A (Point p q)) :
    Code (fun x => decide (level (z.get x) < q)) (7*p+34000*(p+1)) :=
  z.snd.snd.fst.project (wordOrder p) (ltConst p q)

def isSmall (z : Wires A (Point p q)) :
    Code (fun x => small (z.get x)) (7*p+34000*(p+1)) :=
  (z.snd.snd.fst.project (wordOrder p) (ltConst p (2*p+1))).same
    (fun _ => decide_eq_decide.mpr Nat.lt_succ_iff)

def indexCode (h : Shape p q b) (z : Wires A (Point p q)) :
    Code (fun x => (↑(level (clip (z.get x))) : Word b)) (45000*q) := by
  let c := Order.selectBy (wordOrder p) (inRange z) z.snd.snd.fst.word (constant A p 0)
  have he : ∀ x, (if decide (level (z.get x) < q) then (z.get x).2.2.1 else (↑(0:ℕ):Word p)) =
      (clip (z.get x)).2.2.1 := by intro x;simp [clip]
  refine (((c.same he).thenDo (wordOrder p) (liftWidth p b))).weaken ?_
  have := h.dim
  have := h.room
  omega

def magCode (h : Shape p q b) (z : Wires A (Point p q)) :
    Code (fun x => (↑(magnitude (clip (z.get x))) : Word q)) (140000*q) := by
  let i := indexCode h z
  let c := (powerCode h.space i).plus (lowCode h.space i z.snd.snd.snd.word)
  refine (c.same (v:=fun x => (↑(magnitude (clip (z.get x))) : Word q)) ?_).weaken ?_
  · intro x
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (h.clipped_lt _),←Nat.cast_add];rfl
  · have := h.dim;have := h.width;have := h.room;omega

def lengthCode (h : Shape p q b) (z : Wires A (Point p q)) :
    Code (fun x => (↑(length (z.get x)) : Word b)) (140000*q) := by
  let i := indexCode h z
  let c := i.thenDo (wordOrder b) (ltConst b (2*p+1))
  let t := (constant A b (q+2*p)).minus i
  refine ((Order.selectBy (wordOrder b) c (constant A b q) t).same
    (v:=fun x => (↑(length (z.get x)) : Word b)) ?_).weaken ?_
  · intro x
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (h.clipped_lt _),decide_eq_true_eq,Nat.lt_succ_iff]
    unfold length Crossing.bits
    split
    · rfl
    · rw [Nat.cast_sub (by have := clipped (z.get x) h.nonzero;omega)]
  · have := h.dim;have := h.room;omega

def clippedCode (h : Shape p q b) (z : Wires A (Point p q)) (v : Wires A (Word q)) :
    Code (fun x => (↑(shorter (z.get x) (v.get x)) : Word q)) (165000*q) := by
  refine ((lowCode h.space (lengthCode h z) v.word).same
    (v:=fun x => (↑(shorter (z.get x) (v.get x)) : Word q)) ?_).weaken ?_
  · intro x
    have hh : length (z.get x) < 2^b := lt_of_le_of_lt (bits_le _ _ _)
      (by have := h.width;have := h.room;omega)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hh];rfl
  · have := h.dim;have := h.width;omega

end Tiles

end UnitaryQFT.Preprocessing.Wired
