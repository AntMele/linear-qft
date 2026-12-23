import HexagonV2.Uniform.Bridge

/-!
# Writing, reading and checking the output of the four executable generators

The receiver obtains each numbered list together with its wire count.
The estimates below count bit transitions of the writer. They exclude
the search for the schedules.
-/

namespace HexagonV2.Uniform
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C K L N : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

open Printing

/-- Only n and m are needed to run the four programs. The packets are
in ordinary then controlled order, first parallel then successive. -/
def packets (n m : ℕ) : (List Bool × List Bool) × List Bool × List Bool :=
  ((encode (lists n m).1.gates,encode (lists n m).2.gates),
    encode (successive n m).plain,encode (successive n m).controlled)

theorem read_all (n m : ℕ) :
    let b := packets n m
    decode b.1.1 = some ⟨_,(lists n m).1.gates⟩ ∧
    decode b.1.2 = some ⟨_,(lists n m).2.gates⟩ ∧
    decode b.2.1 = some ⟨_,(successive n m).plain⟩ ∧
    decode b.2.2 = some ⟨_,(successive n m).controlled⟩ :=
  ⟨roundtrip _,roundtrip _,roundtrip _,roundtrip _⟩

/-- This is a cost for writing out the gate lists, starting from
binary gate records, including the header for each circuit. -/
theorem output :
    ∃ C D K : ℕ, AllWidths C lists ∧
      ∀ n m : ℕ, 0 < n →
        Streams (lists n m) (successive n m) (K*((n+m)*digits (n+m))) ∧
        ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε → Serial (successive n m) m D ε := by
  obtain ⟨C,_,hf⟩ := bounds
  obtain ⟨b,_,_,hs⟩ := verified
  let D := Listing.budget 1 (2*b)
  refine ⟨C,D,factor C + factor (D+2),hf,?_⟩
  intro n m hn
  obtain ⟨hp,hc⟩ := hf.emission hn m
  have ht := (((hs n m hn).2 _ le_rfl).2.2).streams hn
  have h₁ : factor C ≤ factor C + factor (D+2) := Nat.le_add_right _ _
  have h₂ : factor (D+2) ≤ factor C + factor (D+2) := Nat.le_add_left _ _
  exact ⟨⟨hp.mono (Nat.mul_le_mul_right _ h₁),hc.mono (Nat.mul_le_mul_right _ h₁),
    ⟨ht.plain.mono (Nat.mul_le_mul_right _ h₂),
      ht.controlled.mono (Nat.mul_le_mul_right _ h₂)⟩⟩,
    fun ε he => ((hs n m hn).2 ε he).2.2⟩
end HexagonV2.Uniform
