import UnitaryQFT.Order.Halves

/-! Each pair of opposite records is compared by key. We send the smaller key to the first half, moving the payload with it. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Order

open BitPlans BitPlans.Code
variable {A B I : Type} [Reg A] [Reg B] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {n w q a b k t u : ℕ}

open Voting.Sort
variable {key : A → Word q} {r : Read A (Word q)}


def countKey (key : A → Word q) (x : Fin n → A) (i : Fin n) := (key (x i)).val

def crosses (key : A → Word q) (x : Fin (n+n) → A) (i : Fin n) :=
  decide (countKey key x (R i) < countKey key x (L i))

def compareLayer (key : A → Word q) (x : Fin (n+n) → A) :=
  splice (fun i => if crosses key x i then x (R i) else x (L i))
    (fun i => if crosses key x i then x (L i) else x (R i))

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem layer_perm (key : A → Word q) (x : Fin (n+n) → A) :
    Permutes x (compareLayer key x) := by
  let f := splice (fun i => if crosses key x i then R i else L i)
    (fun i => if crosses key x i then L i else R i)
  have he : Function.Involutive f := by
    intro i
    rcases sides i with ⟨j,rfl⟩|⟨j,rfl⟩ <;> cases h : crosses key x j <;> simp [f,h]
  refine ⟨⟨f,f,he,he⟩,fun i => ?_⟩
  change compareLayer key x i = x (f i)
  rcases sides i with ⟨j,rfl⟩|⟨j,rfl⟩ <;> cases h : crosses key x j <;> simp [f,h,compareLayer]

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem layer_both (key : A → Word q) (x : Fin (n+n) → A) (i : Fin n) :
    countKey key (compareLayer key x) (L i) =
      min (countKey key x (L i)) (countKey key x (R i)) ∧
    countKey key (compareLayer key x) (R i) =
      max (countKey key x (L i)) (countKey key x (R i)) := by
  by_cases h : countKey key x (R i) < countKey key x (L i)
  · rw [min_eq_right h.le,max_eq_left h.le]
    simp only [countKey] at h ⊢
    simp [compareLayer,crosses,countKey,h]
  · rw [min_eq_left (not_lt.mp h),max_eq_right (not_lt.mp h)]
    simp only [countKey] at h ⊢
    simp [compareLayer,crosses,countKey,h]

@[inline] def crossing (h : Reads r key) (i : Fin n) :
    Code (fun x : Fin (n+n) → A => crosses key x i) (1214*(q+1)) := by
  let g (j : Fin (n+n)) := Code.read (f:=fun x : Fin (n+n) → A => key (x j))
    (r:=fun p => Sum.elim Sum.inl (fun v => Sum.inr (j,v)) (r p)) (h.comp (reads_item j A)) (wordOrder q)
  exact (earlier (g (R i)) (g (L i))).weaken (by omega)

def price (q a : ℕ) := 50000*(q+a+1)

@[inline] def layerCode (e : Pos A ≃ Fin a) (h : Reads r key) (n : ℕ) :
    Code (compareLayer (n:=n) key) (n*price q a) := by
  let g (j : Fin (n+n)) := read (r:=fun p => Sum.inr (j,p))
    (f:=fun x : Fin (n+n) → A => x j) (fun _ _ => rfl) e
  let low := gather (Index.fin n) e (v:=fun i x =>
    if crosses key x i then x (R i) else x (L i))
    (fun i => selectBy e (crossing h i) (g (R i)) (g (L i)))
  let high := gather (Index.fin n) e (v:=fun i x =>
    if crosses key x i then x (L i) else x (R i))
    (fun i => selectBy e (crossing h i) (g (L i)) (g (R i)))
  refine ((low.both high).thenDo (joinOrder (arr e n) (arr e n)) (spliceCode e n)).weaken ?_
  simp only [Index.fin,price];ring_nf;omega

end Order

end UnitaryQFT.Preprocessing.Wired
