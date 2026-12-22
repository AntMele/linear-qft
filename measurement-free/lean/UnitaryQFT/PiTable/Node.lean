import UnitaryQFT.PiTable.Arc

/-! A node represents a nonnegative rational number. Keep the power of b separate from the product of odd denominators so that adjoining two intervals only takes products and an addition. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

structure Node where
  num : ℕ
  odd : ℕ
  scale : ℕ
  deriving Repr

namespace Node

def den (z : Node) := z.odd*z.scale
noncomputable def value (z : Node) := (z.num:ℝ)/z.den

def leaf (b i : ℕ) : Node :=
  ⟨b*((4*i+3)*b^2-(4*i+1)), (4*i+1)*(4*i+3), b^4⟩

def join (z r : Node) : Node :=
  ⟨z.num*r.odd*r.scale+r.num*z.odd, z.odd*r.odd,z.scale*r.scale⟩

structure Represents (b i n : ℕ) (z : Node) : Prop where
  positive : 0 < z.den
  power : z.scale = b^(4*n)
  equal : z.value = series b i n

variable {z r : Node}

theorem Represents.num_le (h : Represents b i n z) (hb : 2 ≤ b) : z.num ≤ z.den := by
  have he := h.equal.le.trans (bounded hb i n).2
  have hd := h.positive
  rw [value,div_le_one (by positivity)] at he
  exact_mod_cast he

theorem leaf_rep (hb : 2 ≤ b) (i : ℕ) : Represents b i 1 (leaf b i) := by
  have hp : 4*i+1 ≤ (4*i+3)*b^2 :=
    le_trans (by omega : 4*i+1 ≤ 4*i+3) (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨by unfold den leaf;dsimp;positivity,by simp [leaf],?_⟩
  rw [value,one,den,leaf,pair]
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub hp]
  push_cast
  field_simp

theorem den_join (z r : Node) : (z.join r).den = z.den * r.den := by
  unfold den join
  dsimp only
  ring

theorem join_rep (h : Represents b i n z) (hr : Represents b (i+n) t r) :
    Represents b i (n+t) (z.join r) := by
  refine ⟨by rw [den_join]; exact Nat.mul_pos h.positive hr.positive,
    by rw [mul_add,pow_add,←h.power,←hr.power];rfl,?_⟩
  have ha := h.positive
  have hb := hr.positive
  have hm : 0 < z.scale := Nat.pos_of_mul_pos_left ha
  have ht : (b:ℝ)^(4*n) = z.scale := by exact_mod_cast h.power.symm
  rw [split,←h.equal,←hr.equal,ht,value,value,value,den_join]
  change (((z.num*r.odd*r.scale+r.num*z.odd:ℕ):ℝ) / ↑(z.den * r.den)) = _
  push_cast
  field_simp
  simp only [den,Nat.cast_mul]
  ring

end Node

end UnitaryQFT.Preprocessing.PiTable
