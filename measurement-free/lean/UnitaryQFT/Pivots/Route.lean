import UnitaryQFT.BitPlans.Sampler
import UnitaryQFT.Encoding.RowBits

/-! A row can have several preimages. The circuit uses only the first active one, with the order fixed by the slot addresses. -/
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


structure Route (O J : Type) (d : ℕ) where
  send : O → J
  rank : O → Fin d
  find : J → Fin d → Option O
  spec : ∀ j k o, find j k = some o ↔ send o = j ∧ rank o = k

namespace Route

variable (p : Route O J d)

omit [Fintype O] [Fintype J] [DecidableEq O] [DecidableEq J] in
theorem unique {o v : O} (h : p.send o = p.send v) (g : p.rank o = p.rank v) : o = v :=
  Option.some.inj (((p.spec _ _ o).mpr ⟨h,g⟩).symm.trans ((p.spec _ _ v).mpr ⟨rfl,rfl⟩))

def probe (x : O → Bool) (j : J) (k : Fin d) : Bool :=
  (p.find j k).elim false x

omit [Fintype O] [Fintype J] [DecidableEq O] [DecidableEq J] in
theorem hit (x : O → Bool) (j : J) (k : Fin d) :
    p.probe x j k = true ↔ ∃ o, x o = true ∧ p.send o = j ∧ p.rank o = k := by
  simp only [←p.spec,probe]
  cases p.find j k <;> simp

def first (x : O → Bool) (o : O) :=
  x o && decide (∀ k : Fin d, k < p.rank o → p.probe x (p.send o) k = false)

omit [Fintype J] [Fintype O] [DecidableEq J] [DecidableEq O] in
theorem first_iff (x : O → Bool) (o : O) :
    p.first x o = true ↔ x o = true ∧
      ∀ v, x v = true → p.send v = p.send o → p.rank o ≤ p.rank v := by
  simp only [first,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right (fun _ => ⟨fun h v hv hs => ?_,fun h k hk => ?_⟩)
  · by_contra! hlt
    exact Bool.false_ne_true ((h _ hlt).symm.trans
      ((p.hit x _ _).mpr ⟨v,hv,hs,rfl⟩))
  · by_contra! he
    obtain ⟨v,hv,hs,rfl⟩ := (p.hit x _ _).mp (Bool.eq_true_of_not_eq_false he)
    exact (not_le_of_gt hk) (h v hv hs)

omit [Fintype J] [Fintype O] [DecidableEq J] [DecidableEq O] in
theorem one (x : O → Bool) {o v : O} (ho : p.first x o = true) (hv : p.first x v = true)
    (h : p.send o = p.send v) : o = v := by
  rw [first_iff] at ho hv
  exact p.unique h (le_antisymm (ho.2 _ hv.1 h.symm) (hv.2 _ ho.1 h))

omit [Fintype J] [DecidableEq O] in
theorem exists_first {x : O → Bool} {j : J} (hj : j ∈ (activeSet x).image p.send) :
    ∃ o, p.send o = j ∧ p.first x o = true := by
  let S := (activeSet x).filter (fun o => p.send o = j)
  obtain ⟨v,hv,hs⟩ := mem_image.mp hj
  have hn : S.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hs⟩⟩
  obtain ⟨o,ho,hmin⟩ := S.exists_min_image p.rank hn
  obtain ⟨hx,h⟩ := mem_filter.mp ho
  refine ⟨o,h,(p.first_iff _ _).mpr ⟨(mem_filter.mp hx).2,fun u hu he => ?_⟩⟩
  exact hmin u (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,he.trans h⟩)

end Route

end Pivots

end UnitaryQFT.Preprocessing.Wired
