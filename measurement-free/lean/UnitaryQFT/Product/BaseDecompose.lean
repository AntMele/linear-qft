import UnitaryQFT.Product.BaseGraph
import Mathlib.Combinatorics.Hall.Basic

/-! Any regular adjacency matrix with natural multiplicities supplies
the permutations used by the cyclic lift. Repeated edges are allowed. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Base
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {h n : ℕ}

private theorem matching (A : I → I → ℕ) (rows : ∀ i, ∑ j, A i j = h+1)
    (cols : ∀ j, ∑ i, A i j = h+1) :
    ∃ σ : Equiv.Perm I, ∀ i, 0 < A i (σ i) := by
  let S := fun i => univ.filter (fun j => 0 < A i j)
  have he (U : Finset I) : U.card ≤ (U.biUnion S).card := by
    apply le_of_mul_le_mul_right _ (Nat.succ_pos h)
    calc
      _ = ∑ i ∈ U, ∑ j, A i j := by simp [rows]
      _ = ∑ i ∈ U, ∑ j ∈ U.biUnion S, A i j := by
        refine sum_congr rfl fun i hi => (sum_subset (subset_univ _) ?_).symm
        intro j _ hj
        exact Nat.eq_zero_of_not_pos fun h => hj (mem_biUnion.mpr
          ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
      _ ≤ ∑ i, ∑ j ∈ U.biUnion S, A i j := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = _ := by rw [sum_comm]; simp [cols]
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_exists_injective S).mp he
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (mem_filter.mp (hs i)).2⟩

theorem decompose (A : I → I → ℕ) (rows : ∀ i, ∑ j, A i j = h)
    (cols : ∀ j, ∑ i, A i j = h) :
    ∃ σ : Fin h → Equiv.Perm I, ∀ i j, A i j = ∑ l, if σ l i = j then 1 else 0 := by
  induction h generalizing A with
  | zero =>
    refine ⟨Fin.elim0,fun i j => ?_⟩
    rw [Fintype.sum_empty]
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := A i)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq (rows i))
  | succ h ih =>
    obtain ⟨f,hf⟩ := matching A rows cols
    let B := fun i j => A i j - (if f i = j then 1 else 0)
    have he (i j) : A i j = (if f i = j then 1 else 0) + B i j := by
      unfold B
      by_cases hh : f i = j
      · subst j; simp; have := hf i; omega
      · simp [hh]
    have hr (i : I) : ∑ j, B i j = h := by
      have hh := rows i
      simp only [he i,sum_add_distrib] at hh
      simp at hh
      omega
    have hc (j : I) : ∑ i, B i j = h := by
      have hh := cols j
      simp only [he,sum_add_distrib] at hh
      simp [Equiv.apply_eq_iff_eq_symm_apply] at hh
      omega
    obtain ⟨σ,hσ⟩ := ih B hr hc
    refine ⟨Fin.cons f σ,fun i j => ?_⟩
    rw [Fin.sum_univ_succ,he,hσ]
    simp

theorem exists_of_adjacency (A : Fin n → Fin n → ℕ)
    (rows : ∀ i, ∑ j, A i j = h) (cols : ∀ j, ∑ i, A i j = h)
    (spec : ∀ x : Fin n → ℝ, ∑ u, x u = 0 →
      ∑ v, (∑ u, (A v u : ℝ)*x u)^2 ≤ 9 * (h:ℝ) * ∑ u, (x u)^2) :
    ExistsAt h n := by
  obtain ⟨σ,hσ⟩ := decompose A rows cols
  refine ⟨σ,fun x hx => ?_⟩
  have he (v : Fin n) : ∑ u, (A v u : ℝ)*x u = ∑ l, x (σ l v) := by
    simp only [hσ,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_mul,ite_mul,zero_mul,one_mul]
    rw [sum_comm]
    simp
  simpa only [he] using spec x hx

end UnitaryQFT.Product.Cyclic.Base
