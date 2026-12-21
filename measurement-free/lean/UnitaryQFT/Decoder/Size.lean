import UnitaryQFT.Decoder.Model

/-! General passage from right multiplication in a matrix ring
to the separation property needed by the voting decoder. -/
noncomputable section
namespace UnitaryQFT.Voting
open Decoder Polynomial
open scoped Classical

variable {t : ℕ} {I : Type} [DecidableEq I]

theorem separated_of_edges {α : Color → ColorField} (ha : Colors α)
    (Q : Partitions I) (p : I → Polynomial4) (h0 : ∀ i, (p i).coeff 0 = 1)
    (edges : ∀ u c i j, u ≤ t → Q.Step u c i j →
      ∃ b : Move α, b.level = u ∧ (tag b).1 = c ∧
        X^(t*(t+1)+1) ∣ p i * stepMatrix b - p j) :
    ∃ mate, Q.Separated mate t := by
  have hh (u : ℕ) (c : Color) (i j : I) :
      ∃ d : Color, u ≤ t → Q.Step u c i j →
        ∃ b : Move α, b.level = u ∧ tag b = (c,d) ∧
          X^(t*(t+1)+1) ∣ p i * stepMatrix b - p j := by
    by_cases h : u ≤ t ∧ Q.Step u c i j
    · obtain ⟨b,hb,hc,he⟩ := edges u c i j h.1 h.2
      exact ⟨(tag b).2,fun _ _ => ⟨b,hb,Prod.ext hc rfl,he⟩⟩
    · exact ⟨0,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose m hm using hh
  let C : Coordinates Q m α t := ⟨p,h0,fun {u c i j} => hm u c i j⟩
  exact ⟨m,C.separated ha⟩

/-- We can use every polynomial residue with identity constant term.
The cardinality bound is the same as for the generated subgroup. -/
theorem position_count (t : ℕ) [Fintype ColorField] :
    Fintype.card (Position t) = 2^(128*(t*(t+1))) := by
  have hh : Fintype.card ColorField = 2^8 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 8 (by decide)]
  simp only [Position,M4,Matrix,Fintype.card_fun,Fintype.card_fin,hh,← pow_mul]

theorem growth (ht : 20 ≤ t) : 128*(t*(t+1))+2*t+5 ≤ 2^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [show t+1-1 = t-1+1 by omega,pow_succ]
    nlinarith

/-- At the bottom of the recursion, repeating each of fewer than 2L
bits 2ℓ+1 times leaves room for a quadratic majority circuit. -/
theorem terminal_size {k l L : ℕ} (ht : 20 ≤ t) (hl : l ≤ 2^t)
    (hk : 2^(2^(t-1)) ≤ k) (hL : L ≤ 2^(128*(t*(t+1)))) :
    2*L*(2*l+1)^2 ≤ k := by
  have hp := Nat.two_pow_pos t
  calc
    _ ≤ 2*2^(128*(t*(t+1))) * (4*2^t)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) (Nat.pow_le_pow_left (by omega) _)
    _ = 2^(128*(t*(t+1))+2*t+5) := by rw [pow_add,pow_add,Nat.mul_comm 2 t,pow_mul _ t 2]; ring
    _ ≤ 2^(2^(t-1)) := Nat.pow_le_pow_right (by decide) (growth ht)
    _ ≤ _ := hk

end UnitaryQFT.Voting
