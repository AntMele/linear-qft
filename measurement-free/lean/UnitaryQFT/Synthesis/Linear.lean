import UnitaryQFT.Synthesis.ScalarEnd
import UnitaryQFT.Synthesis.Quarter
import UnitaryQFT.Synthesis.Flags

/-! Separating reversible bit selection from synthesis of phase rotations.
The size of the address space alone does not bound the selection circuit. -/
noncomputable section
namespace UnitaryQFT.Correction
open LinearQFT LinearQFT.Circuit Finset Taylor

variable {q r g : ℕ}

theorem bit_values (p : Address q r) :
    (∀ z, ∃ b, flagValue b = beforeTest (residualTests q r) p z) ∧
    (∀ z, ∃ b, flagValue b = afterTest (residualTests q r) p z) := by
  constructor
  · intro z
    unfold beforeTest
    cases p z.2 with
    | none => exact ⟨(true,false,false),rfl⟩
    | some j =>
      simp only [Option.elim]
      split
      · exact ⟨(false,false,false),by simp [flagValue]⟩
      · exact ⟨(true,false,false),rfl⟩
  · intro z
    unfold afterTest
    cases p z.2 with
    | none => exact ⟨(true,false,false),rfl⟩
    | some j =>
      obtain ⟨a,b,h⟩ := weight_phase j
      simp only [Option.elim]
      split
      · exact ⟨(false,a,b),by simp [flagValue,h]⟩
      · exact ⟨(true,false,false),by simp [flagValue]⟩

def BitSelection (q r g : ℕ) : Prop :=
  ∃ p : Address q r, Good p ∧ FlagCircuit (beforeTest (residualTests q r) p) g ∧
    FlagCircuit (afterTest (residualTests q r) p) g

theorem BitSelection.lookups (h : BitSelection q r g) : Lookups q r (2*g+6) := by
  obtain ⟨p,hp,hx,hy⟩ := h
  exact ⟨p,hp,hx.diagonal_cost,hy.diagonal_cost⟩

end UnitaryQFT.Correction

namespace UnitaryQFT.Dyadic
open Correction

variable {α : ℝ} {C K₁ K₂ K₃ G₁ G₂ G₃ : ℕ}

/-- The address function can be chosen independently of the precision. -/
theorem addresses {p : ℕ} (hp : 16 ≤ p) :
    ∃ a : Address (wordWidth p) (2*(pairIndex p+1)), Good a :=
  good_exists (word_even p) (by rw [pack_size hp]; positivity)
    (by rw [pack_size hp]; exact (word_range p).1)

def Selections (K G : ℕ) : Prop :=
  ∀ p : ℕ, 16 ≤ p → K ≤ 2^p → BitSelection (wordWidth p) (2*(pairIndex p+1)) (G*2^p)

theorem tests_of_selections (h : Selections K₃ G₃) : ResidualTests (K₃+1) (2*G₃+46) := by
  intro p l hp hl
  have he := (h p hp (by nlinarith)).lookups
  have ht := of_lookups (word_even p) (by rw [pack_size hp]; positivity)
    (by rw [pack_size hp]; exact (word_range p).1)
    (show l ≤ _ by rw [pack_size hp]; nlinarith) he
  have hle : 2*(G₃*2^p)+6+40*(wordWidth p*(2*(pairIndex p+1))) ≤ (2*G₃+46)*2^p := by
    rw [pack_size hp]
    have := room hp
    rw [add_mul,mul_assoc]
    omega
  obtain ⟨t,wt,x,y,hx,hy,herr⟩ := ht
  exact ⟨t,wt.trans hle,x,y,hx.mono hle,hy.mono hle,herr⟩

/-- These hypotheses are circuit bounds, not axioms. The conclusion
concerns the existence of the two circuits and does not claim uniformity. -/
theorem upper_of_selections (hα : 0 < α) (hc : Cores K₁ G₁)
    (hs : SignedBatches α C K₂ G₂) (ht : Selections K₃ G₃) :
    ∃ D : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (D * (n + precision ε)) (D * (precision ε + Nat.clog 2 (2*n))) :=
  upper_from_signed hα hc hs (tests_of_selections ht)

theorem exponential_of_selections (hα : 0 < α) (hc : Cores K₁ G₁)
    (hs : SignedBatches α C K₂ G₂) (ht : Selections K₃ G₃) :
    ∃ D : ℕ, ∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (D*n) (D*n) :=
  exponential_from_signed hα hc hs (tests_of_selections ht)

end UnitaryQFT.Dyadic
