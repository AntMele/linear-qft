import UnitaryQFT.Order.CompareLayer

/-! The bitonic invariant gives two smaller bitonic halves after the first comparison layer. Every key in the first half lies below or at every key in the second. -/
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


structure Routine (key : A → Word q) (n k : ℕ) (cond : (Fin n → ℕ) → Prop) where
  act : (Fin n → A) → Fin n → A
  code : Code act k
  perm : ∀ x, Permutes x (act x)
  ordered : ∀ x, cond (countKey key x) → Monotone (countKey key (act x))

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem split_order {x : Fin (n+n) → A} (h : Bitonic (countKey key x)) :
    let y := compareLayer key x
    Bitonic (countKey key (y ∘ L)) ∧ Bitonic (countKey key (y ∘ R)) ∧
      ∀ i j : Fin n, countKey key y (L i) ≤ countKey key y (R j) := by
  let y := compareLayer key x
  have hl (i : Fin n) : countKey key (y ∘ L) i =
      min (countKey key x (L i)) (countKey key x (R i)) := (layer_both key x i).1
  have hr (i : Fin n) : countKey key (y ∘ R) i =
      max (countKey key x (L i)) (countKey key x (R i)) := (layer_both key x i).2
  refine ⟨fun t => ?_,fun t => ?_,fun i j => ?_⟩
  · change Cyclic fun i => t ≤ countKey key (y ∘ L) i
    simp only [hl,le_min_iff];exact low_cyclic (h t)
  · change Cyclic fun i => t ≤ countKey key (y ∘ R) i
    simp only [hr,le_max_iff];exact high_cyclic (h t)
  · rw [(layer_both _ _ i).1,(layer_both _ _ j).2,le_max_iff]
    exact separated (h _) i j (le_min_iff.mp le_rfl)

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem ordered_join {x : Fin (n+n) → A} {y z : Fin n → A}
    (hs : ∀ i j : Fin n, countKey key x (L i) ≤ countKey key x (R j))
    (hy : Permutes (x ∘ L) y) (hz : Permutes (x ∘ R) z)
    (hl : Monotone (countKey key y)) (hr : Monotone (countKey key z)) :
    Monotone (countKey key (splice y z)) := by
  obtain ⟨e,he⟩ := hy
  obtain ⟨f,hf⟩ := hz
  intro i j ij
  rcases sides i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases sides j with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp only [countKey,splice_L,splice_R]
  · exact hl (show i ≤ j from ij)
  · rw [he,hf]
    exact hs (e i) (f j)
  · simp only [Fin.le_def,R,L] at ij;omega
  · exact hr (show i ≤ j from Nat.le_of_add_le_add_left ij)

@[inline] def trivialStage (e : Pos A ≃ Fin a) (key : A → Word q)
    (cond : (Fin 1 → ℕ) → Prop) (h : 6*a ≤ k) : Routine key 1 k cond where
  act := id
  code := (shuffle e (id : Fin 1 → Fin 1)).weaken (by omega)
  perm _ := ⟨Equiv.refl _,fun _ => rfl⟩
  ordered _ _ _ _ _ := le_of_eq (congrArg _ (Subsingleton.elim _ _))

def mergePrice (q a : ℕ) := price q a + 40*a

@[inline] def mergeStep (e : Pos A ≃ Fin a) (h : Reads r key)
    (c : Routine key n k Bitonic) :
    Routine key (n+n) (2*k+n*mergePrice q a) Bitonic where
  act x :=
    let y := compareLayer key x
    splice (c.act (y ∘ L)) (c.act (y ∘ R))
  code := ((layerCode e h n).thenDo (arr e _) (halves e c.code c.code)).weaken
    (by unfold mergePrice;ring_nf;omega)
  perm x := (layer_perm key x).trans (join_perm _ (c.perm _) (c.perm _))
  ordered x hx := by
    obtain ⟨hl,hr,hs⟩ := split_order hx
    exact ordered_join hs (c.perm _) (c.perm _) (c.ordered _ hl) (c.ordered _ hr)

end Order

end UnitaryQFT.Preprocessing.Wired
