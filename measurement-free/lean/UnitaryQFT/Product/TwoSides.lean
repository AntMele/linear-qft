import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Label both sides of a regular bipartite graph by the same finite
type. The resulting rectangular relation is regular in both arguments. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Base
open Finset
variable {V : Type} [Fintype V] {n d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring Bool)

theorem two_sides (hd : G.IsRegularOfDegree d) (hdp : 0 < d) (hn : Fintype.card V = 2*n) :
    ∃ e : (Fin n ⊕ Fin n) ≃ V, (∀ i, c (e (.inl i)) = true) ∧ (∀ i, c (e (.inr i)) = false) := by
  let p := fun x => c x = true
  let S := univ.filter p
  let T := univ.filter (fun x => ¬p x)
  have he : G.IsBipartiteWith S T := by
    constructor
    · exact Set.disjoint_left.mpr fun _ hs ht => (mem_filter.mp ht).2 (mem_filter.mp hs).2
    · intro v w h
      have hh := c.valid h
      simp only [S,T,p,mem_coe,mem_filter,mem_univ,true_and]
      cases hv : c v <;> cases hw : c w <;> simp_all
  have heq : S.card = T.card := by
    have hu := SimpleGraph.isBipartiteWith_sum_degrees_eq he
    simp only [show ∀ x, G.degree x = d from hd,sum_const,smul_eq_mul] at hu
    exact Nat.eq_of_mul_eq_mul_right hdp hu
  have ht := Fintype.card_congr (Equiv.sumCompl p)
  rw [Fintype.card_sum,Fintype.card_subtype,Fintype.card_subtype,hn] at ht
  change S.card + T.card = 2*n at ht
  let l : Fin n ≃ {x // p x} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype]
    change n = S.card
    omega)
  let r : Fin n ≃ {x // ¬p x} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype]
    change n = T.card
    omega)
  refine ⟨(Equiv.sumCongr l r).trans (Equiv.sumCompl p),fun i => (l i).property,fun i => ?_⟩
  exact Bool.eq_false_iff.mpr (r i).property

theorem bidegrees (hd : G.IsRegularOfDegree d) (e : (Fin n ⊕ Fin n) ≃ V)
    (hl : ∀ i, c (e (.inl i)) = true) (hr : ∀ i, c (e (.inr i)) = false) :
    (∀ i, (univ.filter (fun j => G.Adj (e (.inl i)) (e (.inr j)))).card = d) ∧
    (∀ j, (univ.filter (fun i => G.Adj (e (.inl i)) (e (.inr j)))).card = d) := by
  have hdeg (v : V) :
      (∑ i, if G.Adj v (e (.inl i)) then 1 else 0) +
      (∑ j, if G.Adj v (e (.inr j)) then 1 else 0) = d := by
    have h := hd v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,card_filter,
      ← e.sum_comp (fun w => if G.Adj v w then 1 else 0),Fintype.sum_sum_type] at h
    exact h
  have hll (i j) : ¬G.Adj (e (.inl i)) (e (.inl j)) :=
    fun h => c.valid h ((hl i).trans (hl j).symm)
  have hrr (i j) : ¬G.Adj (e (.inr i)) (e (.inr j)) :=
    fun h => c.valid h ((hr i).trans (hr j).symm)
  constructor
  · intro i
    simpa only [card_filter,hll,if_false,sum_const_zero,zero_add] using hdeg (e (.inl i))
  · intro j
    have h := hdeg (e (.inr j))
    simp only [hrr,if_false,sum_const_zero,add_zero] at h
    rw [card_filter,← h]
    exact sum_congr rfl fun i _ => if_congr (G.adj_comm _ _) rfl rfl

end UnitaryQFT.Product.Cyclic.Base
