import LinearQFT.Paper.Matrix

/-! Lemma IV.4 in matrix notation. The same binary matrix works at every precision, with a bound on decoding time for every input. -/

noncomputable section
namespace LinearQFT
open Factory Circuit Decoder DecodeRAM Resource Matrix

theorem recovery_from_modular_syndromes :
    ∃ (A : Family) (E : Explicit A), 0 < A.tau ∧ A.tau < 1 ∧
      (∀ t, ∃ i, t ≤ A.batch i) ∧
      (∀ i, A.batch (i+1) ≤ 4 * A.batch i) ∧
      ∀ i, let m := A.batch i
           let h := A.size i
           let a := E.tables m
           ∃ H : Matrix (Fin h) (Fin m) ℕ,
             m = 4*h ∧ (∀ j k, H j k = 0 ∨ H j k = 1) ∧
             (∀ k, (∑ j, H j k) = A.d) ∧
             (∀ j, (∑ k, H j k) ≤ A.D) ∧
             E.graphTime m ≤ E.factor * m * bits (m+2)^E.polyDegree ∧
             ∀ p : ℕ, 0 < p →
               stream.bitOps (shape m h p A.d A.D) ≤ decoderFactor A.d A.D * (m*p) * bits (m*p+2) ∧
               ∀ z : Fin m → Word p,
                 (∀ k : Fin p, ((layer z k).card : ℝ) ≤ A.tau * m) →
                 solve a A.d A.D ((H.map (Nat.cast : ℕ → Word p)) *ᵥ z) = z := by
  obtain ⟨K⟩ := Expanders.seed_exists
  let A := K.family
  let E := BitCode.explicit K
  refine ⟨A,E,A.tau_pos,A.tau_lt,A.unbounded,A.batch_ratio,?_⟩
  intro i
  let C := A.code i
  have ht := E.tables_correct (A.batch i)
  have hc := E.graph_time (A.batch i)
  rw [exact_size] at ht hc
  refine ⟨C.graph.matrix,rfl,C.graph.matrix_binary,?_,?_,hc,?_⟩
  · intro k
    rw [C.graph.col_sum]
    exact C.regular k
  · intro j
    exact (C.graph.row_sum j).trans_le (C.bounded j)
  intro p hp
  refine ⟨stream_time (Nat.zero_lt_of_lt (A.size_gt i)) hp,?_⟩
  intro z hz
  rw [C.graph.multiply]
  exact (solve_eq C ht _).trans (C.recover hz)

end LinearQFT
