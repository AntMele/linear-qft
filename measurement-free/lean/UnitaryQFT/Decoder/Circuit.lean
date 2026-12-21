import UnitaryQFT.Decoder.Estimates
import UnitaryQFT.Encoding.Batch
import UnitaryQFT.Circuit.Alphabet

/-! Gate counts in the physical alphabet include the cost of writing
the output and clearing intermediate results. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT LinearQFT.Circuit Subword
open Encoding (Computes write copy_compute)

variable {k c : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

theorem write_cost {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    {f : A → Y → Bool} (h : Computes f c) :
    Alphabet (move (write f)) (9*(Fintype.card Y+c)) (Fintype.card Y+c) := by
  apply Alphabet.of_gates
  simpa only [write,width_array,width_bool,mul_one] using copy_compute h

/-- At sufficiently large lengths, the encoder can be written with
a linear number of H, T and CNOT gates. The probability bound is
for the associated decoder. Its gate count is a separate question. -/
theorem physical_encoder (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : Fin k ↪ I)
      (enc : Bits k → I → Bool) (dec : (I → Bool) → Bits k),
      Fintype.card I ≤ 4*k ∧
      Alphabet (move (write enc)) (14616*k) (1624*k) ∧
      (∀ x i, enc x (a i) = x i) ∧
      (∀ x y j, enc (fun i => x i ^^ y i) j = (enc x j ^^ enc y j)) ∧
      ∀ P : I → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (commonFailure enc dec) ≤ 1/(k:ℝ)^5 := by
  obtain ⟨I,fi,di,a,enc,dec,hi,hc,hs,hl,hf⟩ := independent_bits hk ht
  exact ⟨I,fi,di,a,enc,dec,hi,(write_cost hc).mono (by omega) (by omega),hs,hl,hf⟩

end UnitaryQFT.Voting
