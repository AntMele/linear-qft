import UnitaryQFT.Encoding.ReadoutScan
import UnitaryQFT.Synthesis.ReadoutNetwork
import UnitaryQFT.Synthesis.EstimateCost

/-! Explicit physical gate counts for the Appendix I encoder and scan.
The Fourier-label encoder is linear in the total bit length. In the
direct scan only the binary decoder depends on the number of voting
rounds. The inverse truncated transforms are accounted for separately. -/

noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Voting Subword Seed Twirl

variable {k q w b : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {G : Matrix I (Fin k) ℤ} {R : I → Row k} {D : (I → Bool) → LinearQFT.Bits k}

/-- Compile a word matrix into a reversible XOR on a separate target.
The target can contain an arbitrary string. -/
theorem network_write {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J I ℤ}
    (h : Batch.Network A (336*k)) (hj : Fintype.card J ≤ 4*k) (hq : 1 ≤ q) :
    Alphabet (move (write (applyWords (s:=q) A))) (9*(63000*k*q)) (63000*k*q) := by
  apply Alphabet.of_gates
  have he : Fintype.card J * q + 336*k * addBudget q ≤ 63000*k*q := by
    have hh := Nat.mul_le_mul_right q hj
    have hq' := Nat.mul_le_mul_left k hq
    unfold addBudget
    ring_nf at hh hq' ⊢
    omega
  have hc := copy_compute (network h q)
  rw [width_array,width_word] at hc
  exact hc.mono he he

/-- The extra word registers are initialized in the uniform state,
then the transposed encoder is subtracted from the data. -/
theorem spread_physical (hg : Batch.Network Gᵀ (336*k)) (hi : Fintype.card I ≤ 4*k)
    (hk : 1 ≤ k) (hq : 1 ≤ q) :
    Alphabet (spread G q) (9*(63000*k*q)) (63000*k*q) := by
  apply Alphabet.of_gates
  have he : shearBudget q (336*k) k + Fintype.card I*q ≤ 63000*k*q := by
    have hh := Nat.mul_le_mul_right q hi
    have hq' := Nat.mul_le_mul_left k hq
    have hk' := Nat.mul_le_mul_right q hk
    unfold shearBudget addBudget
    ring_nf at hh hq' hk' ⊢
    omega
  exact (spread_cost hg q).mono he he

theorem scan_physical (hg : Batch.Network G (336*k)) (hi : Fintype.card I ≤ 4*k)
    (hr : Represents G R q) (hd : Computes D b) :
    Alphabet (move (write (decode (q:=q) R D))) (9*((52000*k+b)*q)) ((52000*k+b)*q) := by
  apply Alphabet.of_gates
  have hc := copy_compute (scan_cost_tight hg hr hd)
  rw [width_array,width_word,Fintype.card_fin] at hc
  have he : k*q + q*(b+152*(336*k)+101*Fintype.card I) ≤ (52000*k+b)*q := by
    rw [mul_comm q,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  exact hc.mono he he

/-- One code, all word widths. The estimate law is the ideal one
before the truncated transforms are approximated in the gate alphabet. -/
theorem physical_lift (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (G : Matrix I (Fin k) ℤ)
        (R : I → Row k) (D : (I → Bool) → LinearQFT.Bits k),
      Fintype.card I ≤ 4*k ∧ Common R D ∧
      ∀ q : ℕ, 1 ≤ q → Represents G R q ∧
      Alphabet (move (write (applyWords (s:=q) G))) (9*(63000*k*q)) (63000*k*q) ∧
      Alphabet (move (write (applyWords (s:=q) Gᵀ))) (9*(63000*k*q)) (63000*k*q) ∧
      Alphabet (spread G q) (9*(63000*k*q)) (63000*k*q) ∧
      Keeps (copies k (qft q)) (spread G q) (frequencies G) ∧
      Alphabet (move (write (decode (q:=q) R D))) (9*((52000*k+decodingBudget k)*q))
        ((52000*k+decodingBudget k)*q) ∧
      ∀ w : ℕ, 28 ≤ w → ∀ t : Fin k → Word q,
        1-hit (amplitudes G w) (decode R D) t ≤ (q:ℝ)/(k:ℝ)^5 := by
  obtain ⟨I,fi,di,G,R,D,hi,hg,hr,hc,hd⟩ := concrete_code hk ht
  refine ⟨I,fi,di,G,R,D,hi,hc,fun q hq => ⟨hr q,network_write hg.1 hi hq,
    network_write hg.2 (by rw [Fintype.card_fin]; omega) hq,
    spread_physical hg.2 hi (by omega) hq,spread_keeps G q,scan_physical hg.1 hi (hr q) hd,
    ?_⟩⟩
  intro w hw t
  rw [error_identity (hr q) D hw]
  exact scan_failure hw t R D hc

end UnitaryQFT.Readout
