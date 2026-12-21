import UnitaryQFT.Product.Eliminate
import Mathlib.Data.Matrix.Block

/-! Composition of the cyclic checks of Appendix H.  The two rows
of noise maps are indexed by the same seed space. Disjoint groups of
seed coordinates may test either label. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix

variable {M : ℕ} {I K J T L R : Type}

def joinRows (X : Matrix I K (ZMod M)) (Y : Matrix J K (ZMod M)) :
    Matrix (I ⊕ J) K (ZMod M) := Matrix.of (Sum.elim (fun i => X i) (fun j => Y j))

theorem joinRows_mulVec [Fintype K] (X : Matrix I K (ZMod M)) (Y : Matrix J K (ZMod M))
    (v : Grid M K) : joinRows X Y *ᵥ v = Sum.elim (X *ᵥ v) (Y *ᵥ v) := by
  ext i
  cases i <;> rfl

theorem joinRows_mul [Fintype K] (X : Matrix I K (ZMod M)) (Y : Matrix J K (ZMod M))
    (A : Matrix K L (ZMod M)) : joinRows X Y * A = joinRows (X * A) (Y * A) := by
  ext i j
  cases i <;> rfl

theorem joinRows_zero : joinRows (0 : Matrix I K (ZMod M)) (0 : Matrix J K (ZMod M)) = 0 := by
  ext i j
  cases i <;> rfl

theorem joinRows_pair [Fintype K] (X : Matrix I K (ZMod M)) (Y : Matrix J K (ZMod M))
    (A : Matrix L K (ZMod M)) (B : Matrix T K (ZMod M)) :
    joinRows X Y * (joinRows A B)ᵀ =
      fromBlocks (X*Aᵀ) (X*Bᵀ) (Y*Aᵀ) (Y*Bᵀ) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- U and V are the two retained label maps. A and B give the checked
label Au+Bv. Transposing all four gives the substitution on arguments. -/
structure Check (M : ℕ) (I K J : Type) [Fintype I] [DecidableEq K] where
  U : Matrix K I (ZMod M)
  V : Matrix K I (ZMod M)
  A : Matrix J I (ZMod M)
  B : Matrix J I (ZMod M)
  uv : U * Vᵀ = 1
  ab : A * Bᵀ = 0
  av : A * Vᵀ = 0
  bu : B * Uᵀ = 0

namespace Check
variable [Fintype I] [DecidableEq K] [DecidableEq L]
  (f : Check M I K J)

theorem vu : f.V * f.Uᵀ = 1 := by
  simpa only [transpose_mul,transpose_transpose,transpose_one] using congrArg transpose f.uv

theorem ub : f.U * f.Bᵀ = 0 := by
  simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg transpose f.bu

theorem va : f.V * f.Aᵀ = 0 := by
  simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg transpose f.av

variable [Fintype K] (g : Check M K L T)

def thenCheck : Check M I L (J ⊕ T) where
  U := g.U * f.U
  V := g.V * f.V
  A := joinRows f.A (g.A * f.U)
  B := joinRows f.B (g.B * f.V)
  uv := by rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc f.U,f.uv,Matrix.one_mul,g.uv]
  ab := by
    rw [joinRows_pair,f.ab,transpose_mul,Matrix.mul_assoc g.A f.U (f.Vᵀ * g.Bᵀ),← Matrix.mul_assoc f.U,f.uv,
      Matrix.one_mul,g.ab,← Matrix.mul_assoc f.A,f.av,Matrix.zero_mul,Matrix.mul_assoc,f.ub,Matrix.mul_zero,fromBlocks_zero]
  av := by
    rw [joinRows_mul,transpose_mul,← Matrix.mul_assoc,f.av,Matrix.zero_mul,Matrix.mul_assoc,← Matrix.mul_assoc f.U,
      f.uv,Matrix.one_mul,g.av,joinRows_zero]
  bu := by
    rw [joinRows_mul,transpose_mul,← Matrix.mul_assoc,f.bu,Matrix.zero_mul,Matrix.mul_assoc,← Matrix.mul_assoc f.V,
      f.vu,Matrix.one_mul,g.bu,joinRows_zero]

def good (u v : Grid M I) := f.A *ᵥ u + f.B *ᵥ v = 0

theorem good_then {u v : Grid M I} :
    (f.thenCheck g).good u v ↔ f.good u v ∧ g.good (f.U *ᵥ u) (f.V *ᵥ v) := by
  simp only [good,thenCheck,joinRows_mulVec,← mulVec_mulVec]
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (.inl i)),funext (fun i => congrFun h (.inr i))⟩
  · rintro ⟨h,k⟩
    ext i
    cases i with
    | inl i => exact congrFun h i
    | inr i => exact congrFun k i

/-- The label maps turn the checks on the averaged arguments into the
vanishing condition used by the Fourier proof. -/
theorem screen [Fintype J] {S T : Finset (Grid M I)}
    (h : ∀ u ∈ S, ∀ v ∈ T, f.good u v → f.U *ᵥ u = 0 ∧ f.V *ᵥ v = 0)
    (x y : Grid M K) : screens f.Aᵀ f.Bᵀ S T (f.Uᵀ *ᵥ x) (f.Vᵀ *ᵥ y) := by
  intro u hu v hv hp
  rw [passes,transpose_transpose,transpose_transpose] at hp
  obtain ⟨ha,hb⟩ := h u hu v hv hp
  rw [dotProduct_mulVec,dotProduct_mulVec,vecMul_transpose,vecMul_transpose,ha,hb]
  simp

theorem product [NeZero M] (x y : Grid M K) : wave (f.Uᵀ *ᵥ x) (f.Vᵀ *ᵥ y) = wave x y := by
  rw [wave,dotProduct_comm,dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,f.uv,one_mulVec,dotProduct_comm y]
  rfl

end Check
end UnitaryQFT.Product
