import UnitaryQFT.Product.Scale

/-! The arithmetic needed by each block. Both matrix orientations have
bounded row support and every nonzero contribution is a cyclic shift.
Parallel edges can contribute to the same entry. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Net
open Finset Matrix
open scoped Classical
variable {M p b : ℕ} {I C : Type} [Fintype I] [Fintype C]
  (G : Net p b I C)

theorem part_row (i : Fin 5) (v : I × C) :
    (univ.filter fun u => G.part (M := M) i v u ≠ 0).card ≤ degree b i * Fintype.card C := by
  let src (z : Fin (degree b i) × C) := (G.src ⟨i,z.1⟩ v.1,z.2)
  have he : (univ.filter fun u => G.part (M := M) i v u ≠ 0) ⊆ univ.image src := by
    intro u hu
    by_contra hn
    apply (mem_filter.mp hu).2
    rw [part,of_apply]
    apply sum_eq_zero
    intro j _
    by_cases h : u.1 = G.src ⟨i,j⟩ v.1
    · exact (hn (mem_image.mpr ⟨(j,u.2),mem_univ _,Prod.ext h.symm rfl⟩)).elim
    · simp [entry,h]
  exact (card_le_card he).trans (card_image_le.trans (by simp))

theorem part_column (i : Fin 5) (u : I × C) :
    (univ.filter fun v => G.part (M := M) i v u ≠ 0).card ≤ degree b i * Fintype.card C := by
  have hh := G.rev.part_row (M := M) i u
  rw [rev_part] at hh
  exact hh

theorem small_row (v : I × C) :
    (univ.filter fun u => G.small (M := M) v u ≠ 0).card ≤ 4 * (b * Fintype.card C) := by
  rw [Finset.card_filter,Fintype.sum_prod_type]
  have h (i : Fin 4) : (∑ u, if G.small (M := M) v (i,u) ≠ 0 then 1 else 0) ≤
      b * Fintype.card C := by
    have hh := G.part_row (M := M) i.succ v
    rw [Finset.card_filter,degree,Fin.cases_succ] at hh
    exact hh
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans (by simp)

theorem small_column (u : Fin 4 × (I × C)) :
    (univ.filter fun v => G.small (M := M) v u ≠ 0).card ≤ b * Fintype.card C := by
  have hh := G.part_column (M := M) u.1.succ u.2
  rw [degree,Fin.cases_succ] at hh
  exact hh

/-- Formula for implementing a row without visiting its zero entries. -/
theorem shift_sum (i : Fin 5) (v : I × C) (x : Grid M (I × C)) :
    (G.part i *ᵥ x) v =
    ∑ j : Fin (degree b i),
      if v.2 ∈ G.beta ⟨i,j⟩ v.1 then
        ∑ c ∈ G.alpha ⟨i,j⟩ v.1,
          2^(G.shift ⟨i,j⟩ v.1).val * x (G.src ⟨i,j⟩ v.1,c)
      else 0 := by
  simp only [mulVec,dotProduct,part,of_apply,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : v.2 ∈ G.beta ⟨i,j⟩ v.1
  · rw [if_pos h,Fintype.sum_prod_type]
    simp only [entry,h,true_and,ite_and,ite_mul,zero_mul,Finset.sum_ite_irrel,
      Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,ite_true]
    rw [← sum_filter]
    simp
  · simp [entry,h]

end UnitaryQFT.Product.Cyclic.Net
