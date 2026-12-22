import HexagonV2.Network.Sparse

/-!
# Encoder depth before expanding the word additions

Each recursive call reduces the number of input words by four. Both
directions of the circuit have at most 6p+1 stages at level p, with
constant degree on every stage and a linear total number of slots.
-/

noncomputable section
namespace HexagonV2.Network
open LinearQFT LinearQFT.Expanders Matrix Finset UnitaryQFT.Batch

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {c d e f n m B C : ℕ}

theorem recurse_stages [DecidableEq J] {A : Matrix J (Fin m) ℤ}
    {D : Matrix (Fin m) (Fin n) ℤ} (e : J ↪ Fin n)
    (hn : n = 4*m) (hj : Fintype.card J ≤ 2*m) (hb : 1 ≤ B)
    (ha : Program B A (32*m) d) (hc : Sparse D B) :
    Program B (recurse A D e) (32*n) (d+7) := by
  have hh : Program B D _ _ := .leaf hc
  have hp := (Program.leaf (identity (I:=J) hb)).fork ((Program.leaf (pad e hb)).seq hh)
  have he := (Program.leaf (identity (I:=Fin n) hb)).fork ((hh.seq ha).seq hp)
  exact he.mono (by simp only [Fintype.card_fin]; omega) (by omega)

theorem staged (K : Seed) (p : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (A : Matrix J (Fin (count p K.r)) ℤ),
      Fintype.card J ≤ 2 * count p K.r ∧ Both A (4096 * count p K.r) ∧
      Distance (rate K) A ∧ Program (bound K) A (32 * count p K.r) (7*p+1) := by
  classical
  have hb : 1 ≤ bound K := by unfold bound; omega
  induction p with
  | zero =>
    refine ⟨Fin (count 0 K.r), inferInstance, 1, by simp; omega,
      both_one.mono (by rw [Fintype.card_fin]; omega), ?_, ?_⟩
    · intro x hx
      have hn : 0 < count 0 K.r := by rw [count_power]; positivity
      rw [one_mulVec, Fintype.card_fin]
      calc
        _ ≤ (1 / (count 0 K.r : ℝ)) * count 0 K.r :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 1 := div_mul_cancel₀ _ (by positivity)
        _ ≤ _ := by exact_mod_cast hx
    · exact (Program.leaf (identity hb)).mono (by simp; omega) (by decide)
  | succ p ih =>
    obtain ⟨J, iJ, A, hj, ha, hd, ht⟩ := ih
    obtain ⟨D, hs, hc, hdist⟩ := sparse_compressor K p
    have hn := K.next p
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card J ≤ Fintype.card (Fin (count (p+1) K.r)) by
        rw [Fintype.card_fin]; omega)
    exact ⟨_, inferInstance, recurse A D e,
      by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      recurse_cost e hn hj ha hc, recurse_distance e hn (min_le_left _ _) hd hdist,
      by rw [show 7*(p+1)+1 = 7*p+1+7 by omega]; exact recurse_stages e hn hj hb ht hs⟩

end HexagonV2.Network
