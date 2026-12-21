import UnitaryQFT.Decoder.Block

/-! A systematic code with a common error event. Messages and
codewords are identified with the sets of their nonzero positions. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset
open scoped symmDiff

structure Code (k : ℕ) (I Y : Type) [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y] where
  data : I ↪ Y
  enc : Finset I → Finset Y
  dec : Finset Y → Finset I
  systematic : ∀ X i, data i ∈ enc X ↔ i ∈ X
  linear : ∀ X E, enc (X ∆ E) = enc X ∆ enc E
  failure : ∀ P : Y → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
    (independent P).prob (fun e => ∃ X, dec (enc X ∆ support e) ≠ X) ≤
      (Fintype.card Y : ℝ) / (k:ℝ)^8

structure Checks (k : ℕ) (I R : Type) [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] where
  enc : Finset I → Finset R
  dec : Finset R → Finset I → Finset I
  linear : ∀ X E, enc (X ∆ E) = enc X ∆ enc E
  failure : ∀ P : I → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
    (independent P).prob (fun e => ∃ X, dec (enc X) (X ∆ support e) ≠ X) ≤
      (Fintype.card I : ℝ) / (k:ℝ)^8

end UnitaryQFT.Voting
