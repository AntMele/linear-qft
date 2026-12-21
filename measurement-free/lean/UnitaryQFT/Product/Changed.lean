import UnitaryQFT.Product.Reverse

/-! A changed label can be active only near an active position of
an incoming word. Charge that word for at most R+1 consecutive positions. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Net
open Finset Matrix
open scoped Classical
variable {M p b D R : ℕ} [NeZero p] [NeZero M] {I C : Type} [Fintype I] [Fintype C]
  (G : Net p b I C)

theorem part_changed (hp : M+1 = 2^p) (hD : 4 ≤ D)
    (i : Fin 5) (hr : degree b i * Fintype.card C+1 ≤ 2^R)
    (x q : Grid M (I × C)) :
    weight p D (q + G.part i *ᵥ x) ≤ (R+1)*(weight p D q + degree b i*weight p D x) := by
  let A := D*2^R
  let sets (j : Fin (degree b i)) := (active p A x).map (G.lift ⟨i,j⟩).symm.toEmbedding
  have he : active p D (q + G.part i *ᵥ x) ⊆ active p A q ∪ univ.biUnion sets := by
    intro v hv
    obtain ⟨c,hc⟩ := (mem_active _ _).mp hv
    by_contra hn
    rw [mem_union,not_or] at hn
    have hq : A*mag (block q v c) < M :=
      lt_of_not_ge (fun hh => hn.1 ((mem_active _ _).mpr ⟨c,hh⟩))
    have hj (j : Fin (degree b i)) : (⟨i,j⟩ : Ports b) ∉ G.hot A (fun _ => x) v := by
      intro hh
      exact hn.2 (mem_biUnion.mpr ⟨j,mem_univ _,mem_map.mpr
        ⟨_,(mem_filter.mp hh).2,Equiv.symm_apply_apply _ _⟩⟩)
    have hx : A*mag (block (G.part i *ᵥ x) v c) ≤ degree b i * (Fintype.card C * M) := by
      rw [G.part_block hp]
      apply (Nat.mul_le_mul_left A (mag_sum _ _)).trans
      rw [Finset.mul_sum]
      apply le_trans (sum_le_card_nsmul _ _ (Fintype.card C*M) ?_)
      · simp
      · intro j _
        split
        · exact G.weak (hj j)
        · simp
    have hm : A*mag (block (q + G.part i *ᵥ x) v c) < 2^R*M := by
      have hh : block (q + G.part i *ᵥ x) v c = block q v c + block (G.part i *ᵥ x) v c := by
        simp [block,rot,mul_add]
      rw [hh]
      apply lt_of_le_of_lt (Nat.mul_le_mul_left A (mag_add _ _))
      rw [mul_add]
      exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hq hx) (by
        rw [← mul_assoc,add_comm,← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hr)
    exact hm.not_ge (by
      unfold A block
      rw [mul_comm D,mul_assoc]
      exact Nat.mul_le_mul_left _ hc)
  apply (card_le_card he).trans
  apply (card_union_le _ _).trans
  rw [mul_add]
  refine Nat.add_le_add (charge hp hD le_rfl q) (card_biUnion_le.trans ?_)
  simp only [sets,card_map,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_left_comm (R+1)]
  exact Nat.mul_le_mul_left _ (charge hp hD le_rfl x)

theorem changed (hp : M+1 = 2^p) (hD : 4 ≤ D) (hr : b * Fintype.card C + 1 ≤ 2^R)
    (q : Grid M (Fin 4 × (I × C))) (x : Grid M (I × C)) :
    four p D (q + G.smallᵀ *ᵥ x) ≤ (R+1)*(four p D q + 4*b*weight p D x) := by
  have he (i : Fin 4) :
      weight p D (fun z => (q + G.smallᵀ *ᵥ x) (i,z)) ≤
        (R+1)*(weight p D (fun z => q (i,z)) + b*weight p D x) := by
    have h := G.rev.part_changed hp hD i.succ (by simpa [degree]) x (fun z => q (i,z))
    rw [rev_part,degree,Fin.cases_succ] at h
    exact h
  unfold four
  apply (sum_le_sum (s := univ) (fun i _ => he i)).trans
  rw [← Finset.mul_sum,sum_add_distrib,sum_const]
  simp [mul_assoc]

theorem changed_sub (hp : M+1 = 2^p) (hD : 4 ≤ D) (hr : b * Fintype.card C + 1 ≤ 2^R)
    (q : Grid M (Fin 4 × (I × C))) (x : Grid M (I × C)) :
    four p D (q - G.smallᵀ *ᵥ x) ≤ (R+1)*(four p D q + 4*b*weight p D x) := by
  simpa only [mulVec_neg,weight_neg,sub_eq_add_neg] using G.changed hp hD hr q (-x)

end UnitaryQFT.Product.Cyclic.Net
