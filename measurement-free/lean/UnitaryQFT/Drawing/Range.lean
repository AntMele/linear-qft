import UnitaryQFT.Gather.Generate
import UnitaryQFT.Strips.Tickets

/-! Represent an interval by its endpoints. A pair of successive lists passes precisely when each list passes and the first ends at or before the second begins. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Drawing

open BitPlans BitPlans.Code Strips Gather Replicate Digits Sampling
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Report (k : ℕ) := Word (k+1) × Word (k+1) × Bool × Bool

def empty (k : ℕ) : Report k := (((2^(k+1)-1:ℕ):Word (k+1)),0,false,false)

def link (x y : Report k) : Report k :=
  (if decide (x.1.val < y.1.val) then x.1 else y.1,
   if decide (x.2.1.val < y.2.1.val) then y.2.1 else x.2.1,
   x.2.2.1 || y.2.2.1 || decide (y.1.val < x.2.1.val),
   x.2.2.2 || y.2.2.2)

theorem low (x y : Report k) : (link x y).1.val = min x.1.val y.1.val := by
  simp only [link,decide_eq_true_eq]
  split <;> omega

theorem high (x y : Report k) : (link x y).2.1.val = max x.2.1.val y.2.1.val := by
  simp only [link,decide_eq_true_eq]
  split <;> omega

theorem fails (x y : Report k) : (link x y).2.2.1 = true ↔
    x.2.2.1 = true ∨ y.2.2.1 = true ∨ y.1.val < x.2.1.val := by
  simp [link,or_assoc]

theorem present (x y : Report k) : (link x y).2.2.2 = true ↔
    x.2.2.2 = true ∨ y.2.2.2 = true := by simp [link]

theorem top (x : Word (k+1)) : x.val ≤ (empty k).1.val := by
  have hp : 0 < 2^(k+1) := by positivity
  simp only [empty,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : 2^(k+1)-1 < 2^(k+1))]
  have := ZMod.val_lt x
  omega

theorem unit_left (x : Report k) : link (empty k) x = x := by
  refine Prod.ext (ZMod.val_injective _ ?_) (Prod.ext (ZMod.val_injective _ ?_)
    (Prod.ext ?_ ?_))
  · rw [low,min_eq_right (top _)]
  · simp [high,empty]
  · exact Bool.eq_iff_iff.mpr (by simp [fails,empty])
  · exact Bool.eq_iff_iff.mpr (by simp [present,empty])

theorem unit_right (x : Report k) : link x (empty k) = x := by
  refine Prod.ext (ZMod.val_injective _ ?_) (Prod.ext (ZMod.val_injective _ ?_)
    (Prod.ext ?_ ?_))
  · rw [low,min_eq_left (top _)]
  · simp [high,empty]
  · exact Bool.eq_iff_iff.mpr (by rw [fails]; simp [not_lt.mpr (top x.2.1),show (empty k).2.2.1 = false by rfl])
  · exact Bool.eq_iff_iff.mpr (by simp [present,empty])

theorem linked (x y z : Report k) : link (link x y) z = link x (link y z) := by
  refine Prod.ext (ZMod.val_injective _ ?_) (Prod.ext (ZMod.val_injective _ ?_)
    (Prod.ext ?_ ?_))
  · simp only [low,min_assoc]
  · simp only [high,max_assoc]
  · apply Bool.eq_iff_iff.mpr
    simp only [fails,high,low,lt_max_iff,min_lt_iff]
    tauto
  · exact Bool.eq_iff_iff.mpr (by simp [present,or_assoc])

def reduce (k : ℕ) : Reducer (Report k) := ⟨empty k,link,unit_left,unit_right,linked⟩

end Drawing

end UnitaryQFT.Preprocessing.Wired
