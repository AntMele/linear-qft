import UnitaryQFT.Logic.Plan

/-! The two computations share their input in a pair. In a composition, the first output is the input of the second computation. The four permutations below only redirect wires. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Plan

section

variable {A B R D T : Type} [Reg A] [Reg B] [Reg R] [Reg D] [Reg T]

@[inline] def pairFirstW : Pos (((A × B) × R) × (D × T)) ≃ Pos ((A × (B × D)) × (R × T)) where
  toFun := Sum.elim (Sum.elim (Sum.elim (fun i => (.inl (.inl i))) (fun i => (.inl (.inr (.inl i))))) (fun i => (.inr (.inl i)))) (Sum.elim (fun i => (.inl (.inr (.inr i)))) (fun i => (.inr (.inr i))))
  invFun := Sum.elim (Sum.elim (fun i => (.inl (.inl (.inl i)))) (Sum.elim (fun i => (.inl (.inl (.inr i)))) (fun i => (.inr (.inl i))))) (Sum.elim (fun i => (.inl (.inr i))) (fun i => (.inr (.inr i))))
  left_inv := by rintro (((i|i)|i)|(i|i)) <;> rfl
  right_inv := by rintro ((i|(i|i))|(i|i)) <;> rfl

def pairFirst : ((A × (B × D)) × (R × T)) ≃ (((A × B) × R) × (D × T)) where
  toFun z := (((z.1.1,z.1.2.1),z.2.1),(z.1.2.2,z.2.2))
  invFun z := ((z.1.1.1,(z.1.1.2,z.2.1)),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairFirst_read (x : ((A × (B × D)) × (R × T))) (i : Pos (((A × B) × R) × (D × T))) :
    atBit (pairFirst x) i = atBit x (pairFirstW i) := by
  rcases i with (((i|i)|i)|(i|i)) <;> rfl

end

section

variable {A D T B R : Type} [Reg A] [Reg D] [Reg T] [Reg B] [Reg R]

@[inline] def pairNextW : Pos (((A × D) × T) × (B × R)) ≃ Pos ((A × (B × D)) × (R × T)) where
  toFun := Sum.elim (Sum.elim (Sum.elim (fun i => (.inl (.inl i))) (fun i => (.inl (.inr (.inr i))))) (fun i => (.inr (.inr i)))) (Sum.elim (fun i => (.inl (.inr (.inl i)))) (fun i => (.inr (.inl i))))
  invFun := Sum.elim (Sum.elim (fun i => (.inl (.inl (.inl i)))) (Sum.elim (fun i => (.inr (.inl i))) (fun i => (.inl (.inl (.inr i)))))) (Sum.elim (fun i => (.inr (.inr i))) (fun i => (.inl (.inr i))))
  left_inv := by rintro (((i|i)|i)|(i|i)) <;> rfl
  right_inv := by rintro ((i|(i|i))|(i|i)) <;> rfl

def pairNext : ((A × (B × D)) × (R × T)) ≃ (((A × D) × T) × (B × R)) where
  toFun z := (((z.1.1,z.1.2.2),z.2.2),(z.1.2.1,z.2.1))
  invFun z := ((z.1.1.1,(z.2.1,z.1.1.2)),(z.2.2,z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairNext_read (x : ((A × (B × D)) × (R × T))) (i : Pos (((A × D) × T) × (B × R))) :
    atBit (pairNext x) i = atBit x (pairNextW i) := by
  rcases i with (((i|i)|i)|(i|i)) <;> rfl

end

section

variable {A B R D T : Type} [Reg A] [Reg B] [Reg R] [Reg D] [Reg T]

@[inline] def chainFirstW : Pos (((A × B) × R) × (D × T)) ≃ Pos ((A × D) × ((B × R) × T)) where
  toFun := Sum.elim (Sum.elim (Sum.elim (fun i => (.inl (.inl i))) (fun i => (.inr (.inl (.inl i))))) (fun i => (.inr (.inl (.inr i))))) (Sum.elim (fun i => (.inl (.inr i))) (fun i => (.inr (.inr i))))
  invFun := Sum.elim (Sum.elim (fun i => (.inl (.inl (.inl i)))) (fun i => (.inr (.inl i)))) (Sum.elim (Sum.elim (fun i => (.inl (.inl (.inr i)))) (fun i => (.inl (.inr i)))) (fun i => (.inr (.inr i))))
  left_inv := by rintro (((i|i)|i)|(i|i)) <;> rfl
  right_inv := by rintro ((i|i)|((i|i)|i)) <;> rfl

def chainFirst : ((A × D) × ((B × R) × T)) ≃ (((A × B) × R) × (D × T)) where
  toFun z := (((z.1.1,z.2.1.1),z.2.1.2),(z.1.2,z.2.2))
  invFun z := ((z.1.1.1,z.2.1),((z.1.1.2,z.1.2),z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem chainFirst_read (x : ((A × D) × ((B × R) × T))) (i : Pos (((A × B) × R) × (D × T))) :
    atBit (chainFirst x) i = atBit x (chainFirstW i) := by
  rcases i with (((i|i)|i)|(i|i)) <;> rfl

end

section

variable {B D T A R : Type} [Reg B] [Reg D] [Reg T] [Reg A] [Reg R]

@[inline] def chainNextW : Pos (((B × D) × T) × (A × R)) ≃ Pos ((A × D) × ((B × R) × T)) where
  toFun := Sum.elim (Sum.elim (Sum.elim (fun i => (.inr (.inl (.inl i)))) (fun i => (.inl (.inr i)))) (fun i => (.inr (.inr i)))) (Sum.elim (fun i => (.inl (.inl i))) (fun i => (.inr (.inl (.inr i)))))
  invFun := Sum.elim (Sum.elim (fun i => (.inr (.inl i))) (fun i => (.inl (.inl (.inr i))))) (Sum.elim (Sum.elim (fun i => (.inl (.inl (.inl i)))) (fun i => (.inr (.inr i)))) (fun i => (.inl (.inr i))))
  left_inv := by rintro (((i|i)|i)|(i|i)) <;> rfl
  right_inv := by rintro ((i|i)|((i|i)|i)) <;> rfl

def chainNext : ((A × D) × ((B × R) × T)) ≃ (((B × D) × T) × (A × R)) where
  toFun z := (((z.2.1.1,z.1.2),z.2.2),(z.1.1,z.2.1.2))
  invFun z := ((z.2.1,z.1.1.2),((z.1.1.1,z.2.2),z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem chainNext_read (x : ((A × D) × ((B × R) × T))) (i : Pos (((B × D) × T) × (A × R))) :
    atBit (chainNext x) i = atBit x (chainNextW i) := by
  rcases i with (((i|i)|i)|(i|i)) <;> rfl

end

end Plan

end UnitaryQFT.Preprocessing.Wired
