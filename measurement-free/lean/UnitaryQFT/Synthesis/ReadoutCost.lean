import UnitaryQFT.Synthesis.InverseLayer

/-! Composition of the coherent readout. The only variable cost here is
the classical reversible scan, including the binary decoder. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Twirl Subword Dyadic Seed

variable {p b : ℕ} {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem code_size (hp : 256 ≤ p) (hi : Fintype.card I ≤ 4*(pairIndex p+1)) :
    Fintype.card I ≤ 2^p ∧ p+18 ≤ wordWidth p := by
  have hw := (word_range p).1
  rw [← pow_succ',Nat.clog_pow _ _ (by decide)] at hw
  refine ⟨?_,by omega⟩
  apply hi.trans
  rw [← pack_size (by omega : 16 ≤ p)]
  nlinarith

theorem readout_cost (hp : 256 ≤ p) (hi : Fintype.card I ≤ 4*(pairIndex p+1))
    {G : Matrix I (Fin (pairIndex p+1)) ℤ} {R : I → Row (pairIndex p+1)}
    {D : (I → Bool) → LinearQFT.Bits (pairIndex p+1)}
    (hG : Batch.Network Gᵀ (336*(pairIndex p+1))) (hr : Represents G R (wordWidth p))
    (hD : Common R D) (hs : Computes (decode (q:=wordWidth p) R D) b) :
    Erases (wordWidth p) (pairIndex p+1) (130000000 * 2^p + b) := by
  obtain ⟨hn,hq⟩ := code_size hp hi
  obtain ⟨hu,hc⟩ := estimate_cost hG (by decide : 0 < 28) (inverse_layer hq hn)
  have he (t : Words (wordWidth p) (pairIndex p+1)) :
      |1-hit (amplitudes G 28) (decode R D) t| ≤ 1/409600 := by
    rw [error_identity hr D le_rfl,scanError,abs_of_nonneg (Law.prob_nonneg _ _)]
    exact (scan_failure (w:=28) le_rfl t R D hD).trans (readout_error hp)
  obtain ⟨E,hE,hδ⟩ := erase_approx hc hu hs (estimate_keeps G _ _) he
  refine ⟨E,hE.mono ?_,hδ⟩
  rw [width_array,width_word,← pack_size (by omega : 16 ≤ p)]
  have hid := Nat.mul_le_mul_right (wordWidth p) hi
  have hw := Nat.mul_le_mul_left (pairIndex p+1) hq
  unfold shearBudget addBudget
  ring_nf at hid hw ⊢
  omega

end UnitaryQFT.Readout
