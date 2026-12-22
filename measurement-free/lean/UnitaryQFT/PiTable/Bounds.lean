import UnitaryQFT.PiTable.Node

/-! At depth d the denominator uses at most 2^d times the width allowed for one leaf. This also bounds each component of the node. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

def margin (p : ℕ) := digits (p+1)+4
def extent (p d : ℕ) := d+margin p
def capacity (p d : ℕ) := 2^(2^extent p d)

theorem enough (p : ℕ) : 2*p+12 ≤ 2^margin p := by
  have ht : 2*(p+1) ≤ 2^digits (p+1) := Nat.le_pow_clog (by decide) _
  rw [margin,pow_add]
  omega

theorem upper (p : ℕ) : 2^margin p ≤ 64*(p+1) := by
  rw [margin,pow_add]
  have := exp_dyadic (n:=p+1) (by omega)
  omega

theorem extent_le (p : ℕ) : extent p p ≤ 2*p+5 := by
  have := digits_le (p+1)
  unfold extent margin
  omega

theorem next_capacity (p d : ℕ) : capacity p (d+1) = capacity p d * capacity p d := by
  rw [capacity,show extent p (d+1) = extent p d + 1 by unfold extent;omega,
    pow_succ,mul_two,pow_add]
  rfl

theorem cap_mono (p : ℕ) (h : i ≤ j) : capacity p i ≤ capacity p j := by
  unfold capacity extent
  gcongr <;> omega

theorem fits_leaf (hb : b ≤ 3) (hi : i < 2^p) :
    (Node.leaf b i).den ≤ capacity p 0 := by
  have he : 4*i+3 ≤ 2^(p+2) := by rw [pow_add];omega
  calc
    _ ≤ 2^(p+2)*2^(p+2)*2^8 := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 4*i+1 ≤ 2^(p+2)) he)
      ((Nat.pow_le_pow_left hb 4).trans (by decide))
    _ = 2^(2*p+12) := by rw [←pow_add,←pow_add,show p+2+(p+2)+8 = 2*p+12 by omega]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by simpa only [extent,zero_add] using enough p)

structure Safe (p b i d : ℕ) (z : Node) : Prop extends Node.Represents b i (2^d) z where
  fits : z.den ≤ capacity p d

variable {z r : Node}

theorem Safe.bounds (h : Safe p b i d z) (hb : 2 ≤ b) :
    z.num ≤ capacity p d ∧ z.odd ≤ capacity p d ∧ z.scale ≤ capacity p d :=
  ⟨(h.num_le hb).trans h.fits, (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h.positive)).trans h.fits,
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h.positive)).trans h.fits⟩

theorem Safe.join (h : Safe p b i d z) (ht : Safe p b (i+2^d) d r) :
    Safe p b i (d+1) (z.join r) := by
  constructor
  · rw [pow_succ,mul_two]
    exact Node.join_rep h.toRepresents ht.toRepresents
  · rw [Node.den_join,next_capacity]
    exact Nat.mul_le_mul h.fits ht.fits

end UnitaryQFT.Preprocessing.PiTable
