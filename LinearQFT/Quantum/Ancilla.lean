import LinearQFT.Quantum.Branches
import LinearQFT.Fourier.QFT

/-! Initializing an ancillary register, reversible classical updates and readout. -/

noncomputable section
namespace LinearQFT
open Matrix Finset

variable {A B C : Type}

def perm [DecidableEq B] (e : A ≃ B) : Op A B := of fun j i => if j = e i then 1 else 0
def appendKet (A : Type) [DecidableEq A] (v : Ket B) : Op A (A × B) :=
  of fun y i => if y.1 = i then v y.2 else 0

def readRight (A B : Type) [DecidableEq A] [DecidableEq B] [Fintype B] :
    Process (A × B) A := ⟨B, fun s => of fun i z => if (i,s) = z then 1 else 0⟩

def readLeft (A B : Type) [DecidableEq A] [DecidableEq B] [Fintype A] :
    Process (A × B) B := ⟨A, fun s => of fun i z => if (s,i) = z then 1 else 0⟩

section
variable [Fintype A] [DecidableEq B]

theorem perm_apply (e : A ≃ B) (x : Ket A) (y : B) :
    (perm e *ᵥ x) y = x (e.symm y) := by
  classical
  simp only [mulVec, dotProduct, perm, of_apply, ← Equiv.symm_apply_eq, ite_mul, one_mul,zero_mul]
  rw [sum_ite_eq, if_pos (mem_univ _)]

theorem perm_mul (e : A ≃ B) (U : Op C A) (i : B) (j : C) :
    (perm e * U) i j = U (e.symm i) j := by
  classical
  simp only [Matrix.mul_apply, perm, of_apply, ← Equiv.symm_apply_eq, ite_mul, one_mul,zero_mul]
  rw [sum_ite_eq, if_pos (mem_univ _)]

theorem perm_iso [Fintype B] (e : A ≃ B) : IsIso (perm e) := by
  intro x
  rw [show (perm e *ᵥ x) = fun y => x (e.symm y) from funext (perm_apply _ _)]
  exact len_reindex e.symm x

end

section
variable [Fintype A] [DecidableEq A]

theorem append_vec (x : Ket A) (v : Ket B) (i : A) (j : B) :
    (appendKet A v *ᵥ x) (i,j) = v j * x i := by
  simp [appendKet, mulVec, dotProduct, ite_mul]

theorem append_iso [Fintype B] {v : Ket B} (h : len v = 1) :
    IsIso (appendKet A v) := by
  intro x
  apply len_eq_of_sq
  rw [len_sq, Fintype.sum_prod_type, len_sq]
  simp only [append_vec, norm_mul, mul_pow, ← sum_mul, ← len_sq v, h, one_pow, one_mul]

variable [Fintype B] [DecidableEq B]

theorem readRight_apply (s : B) (x : Ket (A × B)) (i : A) :
    ((readRight A B).K s *ᵥ x) i = x (i,s) := by
  simp [readRight, mulVec, dotProduct, ite_mul]

theorem readLeft_apply (s : A) (x : Ket (A × B)) (i : B) :
    ((readLeft A B).K s *ᵥ x) i = x (s,i) := by
  simp [readLeft, mulVec, dotProduct, ite_mul]

theorem readRight_mul (s : B) (U : Op C (A × B)) (i : A) (j : C) :
    ((readRight A B).K s * U) i j = U (i,s) j := by
  simp [readRight, Matrix.mul_apply, ite_mul]

theorem readLeft_mul (s : A) (U : Op C (A × B)) (i : B) (j : C) :
    ((readLeft A B).K s * U) i j = U (s,i) j := by
  simp [readLeft, Matrix.mul_apply, ite_mul]

theorem readRight_tp : (readRight A B).TP := by
  intro x
  change (∑ s : B, len ((readRight A B).K s *ᵥ x)^2) = _
  rw [len_sq_fibers x]
  simp only [len_sq, readRight_apply]

theorem readLeft_tp : (readLeft A B).TP := by
  intro x
  change (∑ s : A, len ((readLeft A B).K s *ᵥ x)^2) = _
  simp only [len_sq, readLeft_apply, Fintype.sum_prod_type]

end
end LinearQFT
