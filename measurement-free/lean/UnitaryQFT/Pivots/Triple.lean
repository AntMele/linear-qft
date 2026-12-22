import UnitaryQFT.Pivots.Choice

/-! Repeat each group into the next. The first active group determines which outgoing edges may be changed. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l : ℕ}


def tri (O : Type) : ThreeRows O ≃ Fin 3 × O where
  toFun := Sum.elim (fun o => (0,o)) (Sum.elim (fun o => (1,o)) (fun o => (2,o)))
  invFun x := sendRow x.1 x.2
  left_inv := by rintro (o|o|o) <;> rfl
  right_inv := by rintro ⟨i,o⟩; fin_cases i <;> rfl

omit [Fintype O] [DecidableEq O] in
theorem tri_send (i : Fin 3) (o : O) : tri O (sendRow i o) = (i,o) :=
  (tri O).apply_symm_apply (i,o)

omit [Fintype O] [Fintype R] [DecidableEq O] [DecidableEq R] in
theorem tri_next (f : O → R) (i : Fin 3) (o : O) :
    repeatNext f (sendRow i o) = nextRow i (f o) := by
  fin_cases i <;> rfl

namespace Route

variable (p : Route O R d)

omit [Fintype O] [Fintype R] [DecidableEq O] [DecidableEq R] in
theorem tripled_spec (j : Groups R) (k : Fin d) (o : ThreeRows O) :
    (if j.2.1 then (p.find j.2.2 k).map (sendRow (j.1-1)) else none) = some o ↔
      repeatNext p.send o = j ∧ p.rank (tri O o).2 = k := by
  obtain ⟨⟨i,v⟩,rfl⟩ := (tri O).symm.surjective o
  change _ = some (sendRow i v) ↔ repeatNext _ (sendRow i v) = _ ∧ p.rank (tri O (sendRow i v)).2 = _
  rw [tri_next,tri_send]
  rcases j with ⟨j,b,r⟩
  cases b
  · simp [nextRow]
  · have he (u : O) : sendRow (j-1) u = sendRow i v ↔ j-1 = i ∧ u = v := by
      rw [← (tri O).injective.eq_iff,tri_send,tri_send,Prod.mk.injEq]
    simp only [if_true,Option.map_eq_some_iff,p.spec,he,nextRow,sub_eq_iff_eq_add,
      Prod.mk.injEq,true_and]
    constructor
    · rintro ⟨_,⟨hs,hr⟩,hj,rfl⟩
      exact ⟨⟨hj.symm,hs⟩,hr⟩
    · rintro ⟨⟨hj,hs⟩,hr⟩
      exact ⟨v,⟨hs,hr⟩,hj.symm,rfl⟩

def tripled : Route (ThreeRows O) (Groups R) d :=
  ⟨repeatNext p.send,fun o => p.rank (tri O o).2,
    fun j k => if j.2.1 then (p.find j.2.2 k).map (sendRow (j.1-1)) else none,
    p.tripled_spec⟩

end Route

end Pivots

end UnitaryQFT.Preprocessing.Wired
