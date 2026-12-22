import UnitaryQFT.TCount.Operations

/-! Concrete witnesses for the paid operation, a free measurement
and initialization. Any Clifford unitary is admitted by its defining
action on Pauli operators. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {A B J K : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype J] [Fintype K]

def record (A : Type) [DecidableEq A] : Op (A × Bool) ((A × Bool) × Bool) :=
  Matrix.of fun z y => if z = (y,y.2) then 1 else 0

def tLast (A : Type) [DecidableEq A] : Sq (A × Bool) :=
  Matrix.diagonal fun y => if y.2 then phase else 1

theorem copied_pauli (i j : Axis) :
    (∀ a b, sigma i a b * sigma j a b = 0) ∨ ∃ l : Axis,
      (∀ a b, sigma i a b * sigma j a b = sigma l a b) ∨
      (∀ a b, sigma i a b * sigma j a b = -sigma l a b) := by
  by_cases e : i.1 = j.1
  · right
    refine ⟨(i.1,i.2 ^^ j.2),?_⟩
    rcases i with ⟨i,u⟩
    rcases j with ⟨j,w⟩
    change i = j at e; subst j
    cases i <;> cases u <;> cases w <;>
      solve | (left; intro a b; cases a <;> cases b <;> simp [sigma,Complex.I_mul_I])
                  | (right; intro a b; cases a <;> cases b <;> simp [sigma,Complex.I_mul_I])
  · left; intro a b
    simp [sigma]
    split_ifs <;> simp_all

theorem record_clifford (F : Frame A J) :
    (F.pair bitFrame).Clifford ((F.pair bitFrame).pair bitFrame) (record A) := by
  rintro ⟨⟨j,i⟩,l⟩
  have he (x y : A × Bool) :
      ((record A)ᴴ * ((F.pair bitFrame).pair bitFrame).op ((j,i),l) * record A) x y =
      F.op j x.1 y.1 * (sigma i x.2 y.2 * sigma l x.2 y.2) := by
    rcases x with ⟨x,a⟩
    rcases y with ⟨y,b⟩
    simp [Matrix.mul_apply,record, mul_assoc]
    exact Or.inl rfl
  rcases copied_pauli i l with h|⟨k,h|h⟩
  · left; ext x y; rw [he,h,mul_zero]; rfl
  · right; refine ⟨(j,k),Or.inl ?_⟩
    ext x y; rw [he,h]; rfl
  · right; refine ⟨(j,k),Or.inr ?_⟩
    ext x y; rw [he,h,mul_neg]; rfl

theorem t_run (F : Frame A J) :
    Run (F.pair bitFrame) (F.pair bitFrame) 1 (tLast A) := by
  apply Run.paid (record_clifford F)
  intro v; funext ⟨x,a⟩
  cases a <;> simp [tLast,foldBit,record,mulVec,dotProduct,diagonal_apply,
    ite_and]

def appendKet (A : Type) [DecidableEq A] (v : Ket B) : Op A (A × B) :=
  Matrix.of fun z x => if z.1 = x then v z.2 else 0

theorem append_clifford (F : Frame A J) {G : Frame B K} {v : Ket B}
    (hs : G.Stable v) (hv : len v = 1) :
    F.Clifford (F.pair G) (appendKet A v) := by
  rintro ⟨i,j⟩
  have he : (appendKet A v)ᴴ * (F.pair G).op (i,j) * appendKet A v =
      (G.r v j : ℂ) • F.op i := by
    rw [G.cr,ev_sum]
    ext x y
    simp [Matrix.mul_apply,appendKet,Fintype.sum_prod_type,sum_mul, apply_ite (conj : ℂ → ℂ)]
    rw [sum_comm]
    apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro w _; ring
  rw [he]
  have h := hs j
  rw [hv,one_pow] at h
  rcases h with h|h|h
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨i,Or.inl (by simp [h])⟩
  · exact Or.inr ⟨i,Or.inr (by simp [h])⟩
