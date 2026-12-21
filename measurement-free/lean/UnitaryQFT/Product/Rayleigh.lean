import UnitaryQFT.Product.Ramanujan
import UnitaryQFT.Product.TwoSides
import UnitaryQFT.Product.Matching

/-! Appendix H. To bound the rectangular adjacency operator A, apply
the Rayleigh estimate for the full bipartite graph to (Ax, Lx), where
L is the spectral bound. For centered x this vector is orthogonal to
both constant color classes. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Base
open Finset Matrix
open scoped Real

variable {V : Type} [Fintype V] {n d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring Bool) (e : (Fin n ⊕ Fin n) ≃ V)
  (hl : ∀ i, c (e (.inl i)) = true) (hr : ∀ i, c (e (.inr i)) = false)

private def pair (y z : Fin n → ℝ) (v : V) := Sum.elim y z (e.symm v)

private theorem pair_sum (y z : Fin n → ℝ) :
    ∑ v, pair e y z v = (∑ i, y i) + ∑ j, z j := by
  rw [← e.sum_comp,Fintype.sum_sum_type]
  simp [pair]

include hl hr in
omit [DecidableRel G.Adj] in
private theorem pair_signed (y z : Fin n → ℝ) :
    ∑ v, (if c v then (1:ℝ) else -1) * pair e y z v = (∑ i, y i) - ∑ j, z j := by
  rw [← e.sum_comp,Fintype.sum_sum_type]
  simp [pair,hl,hr,sub_eq_add_neg]

private theorem pair_dot (y z : Fin n → ℝ) :
    pair e y z ⬝ᵥ pair e y z = (∑ i, (y i)^2) + ∑ j, (z j)^2 := by
  rw [dotProduct,← e.sum_comp,Fintype.sum_sum_type]
  simp [pair,sq]

include hl hr in
private theorem pair_adjacency (y z : Fin n → ℝ) :
    pair e y z ⬝ᵥ (G.adjMatrix ℝ *ᵥ pair e y z) =
      2 * ∑ i, y i * ∑ j ∈ univ.filter (fun j => G.Adj (e (.inl i)) (e (.inr j))), z j := by
  have hll (i j) : ¬G.Adj (e (.inl i)) (e (.inl j)) :=
    fun h => c.valid h ((hl i).trans (hl j).symm)
  have hrr (i j) : ¬G.Adj (e (.inr i)) (e (.inr j)) :=
    fun h => c.valid h ((hr i).trans (hr j).symm)
  have h (v : V) : (G.adjMatrix ℝ *ᵥ pair e y z) v =
      (∑ i, if G.Adj v (e (.inl i)) then y i else 0) +
      (∑ j, if G.Adj v (e (.inr j)) then z j else 0) := by
    rw [mulVec,dotProduct,← e.sum_comp,Fintype.sum_sum_type]
    simp [pair,SimpleGraph.adjMatrix_apply,ite_mul]
  rw [dotProduct,← e.sum_comp,Fintype.sum_sum_type,two_mul]
  simp only [h,hll,hrr,if_false,sum_const_zero,zero_add,add_zero,pair,Equiv.symm_apply_apply,
    Sum.elim_inl,Sum.elim_inr,sum_filter,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_ite,mul_ite,mul_zero,mul_zero]
  exact if_congr (G.adj_comm _ _) (mul_comm _ _) rfl

include hl hr in
private theorem rayleigh (hd : 3 ≤ d) (σ : Fin d → Equiv.Perm (Fin n))
    (hσ : ∀ (x : Fin n → ℝ) (i : Fin n),
      ∑ j, x (σ j i) = ∑ j ∈ univ.filter (fun j => G.Adj (e (.inl i)) (e (.inr j))), x j)
    (bound : ∀ f : V → ℝ, (∑ v, f v = 0) →
      (∑ v, (if c v then (1:ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ 2 * √((d:ℝ)-1) * (f ⬝ᵥ f)) : Good σ := by
  intro x hx
  let L := 2 * √((d:ℝ)-1)
  let y := fun i => ∑ j, x (σ j i)
  let z := fun i => L*x i
  have hd' : 0 < (d:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  have hL : 0 < L := by unfold L; positivity
  have hy : ∑ i, y i = 0 := by
    unfold y
    rw [sum_comm]
    simp_rw [Equiv.sum_comp,hx,sum_const_zero]
  have hz : ∑ j, z j = 0 := by unfold z; rw [← mul_sum,hx,mul_zero]
  have hf := bound (pair e y z) (by rw [pair_sum,hy,hz,add_zero])
    (by rw [pair_signed G c e hl hr,hy,hz,sub_zero])
  have he (i : Fin n) : y i * ∑ j, z (σ j i) = L*(y i)^2 := by
    unfold z y
    rw [← mul_sum]
    ring
  have hz' : ∑ j, (z j)^2 = L^2*∑ j, (x j)^2 := by simp only [z,mul_pow,← mul_sum]
  have hu : 2 * (L * ∑ i, (y i)^2) ≤ L * ((∑ i, (y i)^2) + L^2 * ∑ i, (x i)^2) := by
    apply (le_abs_self _).trans
    rw [pair_adjacency G c e hl hr,pair_dot,hz'] at hf
    simp_rw [← hσ,he,← mul_sum] at hf
    exact hf
  have h₁ : ∑ i, (y i)^2 ≤ L^2 * ∑ i, (x i)^2 := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [hu]
  have h₂ : L^2 ≤ 9 * (d:ℝ) := by
    unfold L
    rw [mul_pow,Real.sq_sqrt hd'.le]
    linarith
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

theorem GraphFamily.matchings (family : GraphFamily) (d : ℕ) (hd : 3 ≤ d) (i : ℕ) :
    ExistsAt d (2^i*d) := by
  obtain ⟨G,dec,hG,c,hc⟩ := family d hd i
  have hn : Fintype.card (Fin (2^(i+1)*d)) = 2*(2^i*d) := by
    rw [Fintype.card_fin,pow_succ]; ring
  obtain ⟨e,hl,hr⟩ := two_sides G c hG (by omega) hn
  obtain ⟨h₁,h₂⟩ := bidegrees G c hG e hl hr
  obtain ⟨σ,hσ⟩ := matching_sums (fun u v => G.Adj (e (.inl u)) (e (.inr v))) h₁ h₂
  exact ⟨σ,rayleigh G c e hl hr hd σ hσ hc⟩

end UnitaryQFT.Product.Cyclic.Base
