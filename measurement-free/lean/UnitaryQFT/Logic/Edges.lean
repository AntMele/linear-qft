import UnitaryQFT.Logic.Stack

/-! For a sparse matrix, the forward and transpose circuits traverse the same edges with opposite orientations. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Batch Encoding
set_option synthInstance.maxSize 2048

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {s a b : ℕ}

namespace Net

def edgePlan (s : ℕ) (e : Index K) (u : K → I) (v : K → J) : Plan (V I s) (V J s) :=
  distribute s e v (fun k j => .inr (u k,j))

def edges (e : Index K) (u : K → I) (v : K → J) : Net I J :=
  ⟨fun s => edgePlan s e u v,fun s => edgePlan s e v u⟩

def Incidence (u : K → I) (v : K → J) (A : Matrix J I ℤ) : Prop :=
  ∀ j i, A j i = ∑ k, if j = v k ∧ i = u k then 1 else 0

variable {u : K → I} {v : K → J} {A : Matrix J I ℤ}

omit [Fintype I] [Fintype J] [DecidableEq K] in
theorem Incidence.transpose (h : Incidence u v A) : Incidence v u Aᵀ := by
  intro i j
  rw [transpose_apply,h]
  simp only [and_comm]

omit [DecidableEq K] in
theorem Incidence.go (h : Incidence u v A) (s : ℕ) (e : Index K) :
    (edgePlan s e u v).Computes (applyWords A) := by
  convert distribute_has e v (fun k => reads_item (u k) (Word s)) using 1
  funext x j
  unfold Incidence at h
  simp only [applyWords,h,Int.cast_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases hj : j = v k <;> simp [hj]

omit [DecidableEq K] in
theorem Incidence.prints (h : Incidence u v A) (e : Index K) (ha : Batch.Both A e.count) :
    (edges e u v).Prints A e.count :=
  ⟨ha,fun s => h.go s e,fun s => h.transpose.go s e,
    fun _ => distribute_cost _ _ _ _,fun _ => distribute_cost _ _ _ _⟩

def inject (e : Index I) (v : I ↪ J) : Net I J := edges e id v

theorem inject_prints (e : Index I) (v : I ↪ J) :
    (inject e v).Prints (Batch.padding v) e.count := by
  apply Incidence.prints _ e (e.card ▸ both_padding v)
  intro j i
  rw [sum_eq_single i]
  · simp [Batch.padding,eq_comm]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

def same (e : Index I) : Net I I := edges e id id

theorem same_prints (e : Index I) :
    (same e).Prints 1 e.count := by
  apply Incidence.prints _ e (e.card ▸ both_one)
  intro j i
  simp [Matrix.one_apply,ite_and,eq_comm]

end Net

end UnitaryQFT.Preprocessing.Wired
