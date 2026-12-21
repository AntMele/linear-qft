import UnitaryQFT.Product.Single

/-! Transposing the sparse matrices exchanges the binary columns but
preserves the shift. The lifted graph swaps sides and negates positions. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Net
open Finset Matrix
open scoped Classical
variable {M p b D R T g : ℕ} [NeZero p] {I C : Type} [Fintype I] [Fintype C]
  (G : Net p b I C)

def rev : Net p b I C where
  src e := (G.src e).symm
  shift e i := G.shift e ((G.src e).symm i)
  alpha e i := G.beta e ((G.src e).symm i)
  beta e i := G.alpha e ((G.src e).symm i)

omit [Fintype I] [Fintype C] [NeZero p] in
theorem rev_part (i : Fin 5) : G.rev.part (M := M) i = (G.part i)ᵀ := by
  ext u v
  rw [transpose_apply,part,of_apply,part,of_apply]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : v.1 = (G.src ⟨i,j⟩).symm u.1
  · have hs : u.1 = G.src ⟨i,j⟩ v.1 := by rw [h,Equiv.apply_symm_apply]
    simp only [entry,rev,h,Equiv.apply_symm_apply,true_and,and_comm]
  · have hs : u.1 ≠ G.src ⟨i,j⟩ v.1 := by simpa [Equiv.eq_symm_apply,eq_comm] using h
    simp [entry,rev,hs,h]

def neg (I : Type) (p : ℕ) : Equiv.Perm (I × ZMod p) where
  toFun z := (z.1,-z.2)
  invFun z := (z.1,-z.2)
  left_inv z := by simp
  right_inv z := by simp

omit [Fintype I] [Fintype C] [NeZero p] in
theorem rev_edges (i : Fin 5) (U V : Finset (I × ZMod p)) :
    G.rev.edges i U V =
      G.edges i (V.map (neg I p).toEmbedding) (U.map (neg I p).toEmbedding) := by
  rw [reverse,edges,sum_map]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]
  refine sum_congr rfl fun j _ => ?_
  have h : G.lift ⟨i,j⟩ (neg I p u) = neg I p ((G.rev.lift ⟨i,j⟩).symm u) := by
    simp [lift,neg,rev,sub_eq_add_neg,add_comm]
  change _ = if G.lift ⟨i,j⟩ (neg I p u) ∈ _ then _ else _
  simp [h]

omit [Fintype C] in
theorem rev_mix (h : G.Mix g) : G.rev.Mix g := by
  intro i U V
  rw [rev_edges]
  have e := h i (V.map (neg I p).toEmbedding) (U.map (neg I p).toEmbedding)
  simp only [card_map,Nat.cast_mul] at e ⊢
  rwa [mul_right_comm _ (V.card : ℝ)] at e
omit [Fintype C] in
theorem part_block (hp : M+1 = 2^p) (v : I × ZMod p) (c : C)
    (x : Grid M (I × C)) (i : Fin 5) [Fintype C] :
    block (G.part i *ᵥ x) v c =
      ∑ j : Fin (degree b i),
        if c ∈ G.beta ⟨i,j⟩ v.1 then G.arrival (fun _ => x) v ⟨i,j⟩ else 0 := by
  simp only [block,mulVec,dotProduct,part,of_apply,Finset.sum_mul]
  rw [sum_comm]
  unfold rot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => G.entry_dot hp v c (fun _ => x) ⟨i,j⟩

end UnitaryQFT.Product.Cyclic.Net
