import UnitaryQFT.Product.Recursive

/-! The two shears in Appendix H over arbitrary cyclic moduli.
For the recursion it is convenient to store the three groups in order
(q,x,z), putting the group we retain first. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix

variable {M : ℕ} {I K J T L R : Type}

def cols (X : Matrix I K (ZMod M)) (Y : Matrix I J (ZMod M)) :
    Matrix I (K ⊕ J) (ZMod M) := (joinRows Xᵀ Yᵀ)ᵀ

theorem cols_pair [Fintype K] [Fintype J] (X : Matrix I K (ZMod M)) (Y : Matrix I J (ZMod M))
    (A : Matrix L K (ZMod M)) (B : Matrix L J (ZMod M)) :
    cols X Y * (cols A B)ᵀ = X*Aᵀ + Y*Bᵀ := by
  ext i j
  simp [cols,joinRows,Matrix.mul_apply,Fintype.sum_sum_type]

theorem cols_vec [Fintype K] [Fintype J] (X : Matrix I K (ZMod M)) (Y : Matrix I J (ZMod M))
    (v : Grid M (K ⊕ J)) : cols X Y *ᵥ v = X *ᵥ (v ∘ Sum.inl) + Y *ᵥ (v ∘ Sum.inr) := by
  ext i
  simp [cols,joinRows,mulVec,dotProduct,Fintype.sum_sum_type]

namespace Shear
variable [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
  (A B : Matrix R K (ZMod M)) (D : Matrix R R (ZMod M))

abbrev Triple (K R : Type) := K ⊕ (R ⊕ R)

def q (u : Grid M (Triple K R)) := u ∘ Sum.inl
def x (u : Grid M (Triple K R)) := u ∘ Sum.inr ∘ Sum.inl
def z (u : Grid M (Triple K R)) := u ∘ Sum.inr ∘ Sum.inr

def first := cols B (cols D (1 : Matrix R R (ZMod M)))
def second := cols (-A) (cols (1 : Matrix R R (ZMod M)) (A*Bᵀ-Dᵀ))

def pair : Check M (Triple K R) K (R ⊕ R) where
  U := cols 1 (cols Aᵀ 0)
  V := cols 1 (cols 0 (-Bᵀ))
  A := joinRows (first B D) 0
  B := joinRows 0 (second A B D)
  uv := by simp [cols_pair]
  ab := by
    have hab : first B D * (second A B D)ᵀ = 0 := by
      simp only [first,second,cols_pair,transpose_sub,transpose_neg,transpose_mul,
        transpose_transpose,transpose_one,Matrix.mul_neg,Matrix.mul_one,Matrix.one_mul]
      abel
    rw [joinRows_pair,hab]
    simp
  av := by
    rw [joinRows_mul]
    simp [first,cols_pair,joinRows_zero]
  bu := by
    rw [joinRows_mul]
    simp [second,cols_pair,joinRows_zero]

theorem left (u : Grid M (Triple K R)) :
    (pair A B D).U *ᵥ u = q u + Aᵀ *ᵥ x u := by
  simp [pair,q,x,cols_vec,Function.comp_def]

theorem right (v : Grid M (Triple K R)) :
    (pair A B D).V *ᵥ v = q v - Bᵀ *ᵥ z v := by
  simp [pair,q,z,cols_vec,Function.comp_def,sub_eq_add_neg,neg_mulVec]

omit [DecidableEq K] in
theorem first_vec (u : Grid M (Triple K R)) :
    first B D *ᵥ u = D *ᵥ x u + B *ᵥ q u + z u := by
  simp [first,q,x,z,cols_vec,Function.comp_def,add_comm,add_left_comm]

omit [DecidableEq K] in
theorem second_vec (v : Grid M (Triple K R)) :
    second A B D *ᵥ v = -(Dᵀ *ᵥ z v + A *ᵥ (q v - Bᵀ *ᵥ z v) + -x v) := by
  simp only [second,cols_vec,neg_mulVec,one_mulVec,sub_mulVec,mulVec_sub,
    ← mulVec_mulVec,q,x,z,Function.comp_def]
  abel

theorem checked (u v : Grid M (Triple K R)) :
    (pair A B D).good u v ↔ D *ᵥ x u + B *ᵥ q u + z u = 0 ∧
       Dᵀ *ᵥ z v + A *ᵥ (q v - Bᵀ *ᵥ z v) + -x v = 0 := by
  simp only [Check.good,pair,joinRows_mulVec,zero_mulVec,first_vec,second_vec]
  constructor
  · intro h
    constructor
    · ext i
      simpa using congrFun h (Sum.inl i)
    · ext i
      apply neg_eq_zero.mp
      simpa using congrFun h (Sum.inr i)
  · rintro ⟨h,k⟩
    rw [h,k]
    ext i
    cases i <;> simp

end Shear
end UnitaryQFT.Product
