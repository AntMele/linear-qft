import HexagonV2.Network.Length

/-!
# A single encoder has both distance and a bounded-degree schedule

The output checks and the transpose for kickback are obtained from
the same matrix. Both use a linear total number of word slots.
-/

noncomputable section
namespace HexagonV2.Network
open LinearQFT LinearQFT.Expanders Matrix Finset UnitaryQFT.Batch

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {c d e f n m B C : ℕ}

theorem staged_encoder :
    ∃ (η : ℝ) (D : ℕ), 0 < η ∧ ∀ (I : Type) [Fintype I] [Nonempty I],
      ∃ (J : Type) (_ : Fintype J) (A : Matrix J I ℤ),
        Fintype.card J ≤ D * Fintype.card I ∧
        Certificate A D ∧ Distance η A := by
  classical
  obtain ⟨K⟩ := seed_exists
  let L := 4*count 0 K.r
  let D := 1 + 4096*L + bound K
  refine ⟨rate K,D,rate_pos K,?_⟩
  intro I _ _
  let n := Fintype.card I
  let p := Nat.clog 4 n
  obtain ⟨hp,hu⟩ := length_bounds K n Fintype.card_pos
  obtain ⟨J,f,A,hj,ha,hd,ht⟩ := staged K p
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (count p K.r)) by rw [Fintype.card_fin]; exact hp)
  have hc : n + 4096 * count p K.r ≤ D*n := by
    have hh : n + 4096 * count p K.r ≤ n + 4096*(L*n) := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ hu) _
    unfold D
    rw [add_mul,add_mul,one_mul,mul_assoc]
    exact hh.trans (Nat.le_add_right _ _)
  have hb : 1 ≤ bound K := by unfold bound; omega
  refine ⟨J,f,A * padding e,?_,⟨((both_padding e).seq ha).mono hc,bound K,
    Nat.le_add_left _ _,?_⟩,?_⟩
  · exact hj.trans ((show 2*count p K.r ≤ n+4096*count p K.r by omega).trans hc)
  · have hh : p ≤ Nat.clog 2 n := (power_four n Fintype.card_pos).2.2
    exact ((Program.leaf (pad e hb)).seq ht).mono
      (by rw [Fintype.card_fin]; change n + _ + _ ≤ D*n; omega)
      (by change 1 + (7*p+1) ≤ 7*Nat.clog 2 n + 2; omega)
  · intro x hx
    rw [← mulVec_mulVec]
    apply le_trans _ (hd _ (by rw [wt_padding]; exact hx))
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (rate_pos K).le

end HexagonV2.Network
