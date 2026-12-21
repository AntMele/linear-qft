import UnitaryQFT.Product.Detection

/-! Count the edges carrying the active positions in both directions. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Net
open Finset Matrix
open scoped Classical
variable {M p b D R T g : ℕ} [NeZero p] {I C : Type} [Fintype I] [Fintype C]
  (G : Net p b I C)

def edges (i : Fin 5) (U V : Finset (I × ZMod p)) :=
  ∑ v ∈ V, ∑ j : Fin (degree b i), if G.lift ⟨i,j⟩ v ∈ U then 1 else 0

def Mix (g : ℕ) : Prop :=
  ∀ (i : Fin 5) (U V : Finset (I × ZMod p)),
    let n := ((degree b i * U.card : ℕ) : ℝ)
    (G.edges i U V : ℝ) ≤ n*V.card/Fintype.card (I × ZMod p) + g*√(n*V.card)

omit [NeZero p] [Fintype I] [Fintype C] in
theorem reverse (i : Fin 5) (U V : Finset (I × ZMod p)) :
    G.edges i U V =
      ∑ u ∈ U, (univ.filter fun k : Fin (degree b i) => (G.lift ⟨i,k⟩).symm u ∈ V).card := by
  unfold edges
  simp_rw [Finset.card_filter]
  rw [sum_comm,sum_comm (s := U)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  refine Finset.card_bij (fun v _ => G.lift ⟨i,j⟩ v) ?_ ?_ ?_
  · intro v hv
    simpa using And.symm (mem_filter.mp hv)
  · exact fun _ _ _ _ h => (G.lift ⟨i,j⟩).injective h
  · intro u hu
    exact ⟨_,mem_filter.mpr ⟨(mem_filter.mp hu).2,
      by rw [Equiv.apply_symm_apply]; exact (mem_filter.mp hu).1⟩,Equiv.apply_symm_apply _ _⟩

omit [Fintype C] in
theorem over_edges (X : Fin 5 → Grid M (I × C)) :
    T*(G.overload D T X).card ≤ ∑ i, G.edges i (active p D (X i)) (G.overload D T X) := by
  unfold edges
  rw [sum_comm]
  conv_lhs => rw [Nat.mul_comm,← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun v hv => ?_
  have h := (mem_filter.mp hv).2.le
  unfold hot at h
  rw [Finset.card_filter,Fintype.sum_sigma] at h
  exact h

theorem large_edges (sender : G.Sends M) (recv : G.Detects M T)
    (margin : 8192*(Fintype.card (Ports b)*Fintype.card C+1) ≤ D)
    {X : Fin 5 → Grid M (I × C)} {z : Grid M (I × C)}
    (zero : ∀ v c, G.collect v (G.arrival X v) c + block z v c = 0)
    (i : Fin 5) :
    degree b i * weight p 32 (X i) ≤
      4 * G.edges i (active p 32 (X i)) (G.overload D T X ∪ active p D z) := by
  rw [reverse,Finset.mul_sum,weight,Nat.mul_comm,← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun u hu => ?_
  refine (sender i u (block (X i) u) ((mem_active _ _).mp hu)).trans (Nat.mul_le_mul_left 4 ?_)
  apply card_le_card
  intro k hk
  apply mem_filter.mpr
  refine ⟨mem_univ _,G.arrives (e := ⟨i,k⟩) recv margin zero ?_⟩
  simpa only [arrival,Equiv.apply_symm_apply] using (mem_filter.mp hk).2

end UnitaryQFT.Product.Cyclic.Net
