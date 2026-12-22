import UnitaryQFT.Sandwich.Generate

/-! For every accuracy, this circuit generator uses the short transform constructed from the two comparison layers. No search for the full transform is used. The cost of the gate emission here concerns the outer scan only. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sandwich

open Twirl Layer Sampling Omitted
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p q r g m n k b i d w s : ℕ} {δ ε : ℝ} {a : Circuit A} {c : Circuit (A × B)}

open Payment
variable {c₀ : Compact.Machine} {N : ℕ}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff

open Filter Outer
open Dyadic (wordWidth pairIndex)
open Correction (tol)
variable {u : Layer.Settings}

namespace Family
variable (t : Family)

def program (n m : ℕ) (hn : 0 < n) := Listing.build t.short (7*t.K) n m hn
def budget := Listing.budget (7*t.K) (Amplifier.factorG t.G)

theorem correct {n m : ℕ} (hn : 0 < n) {ε : ℝ} (he : 1/(2:ℝ)^m ≤ ε) :
    (t.program n m hn).Valid m t.budget ε :=
  t.short_ok.valid (Nat.mul_pos (by decide) t.positive) hn he

theorem outer :
    ∃ T : ℕ, ∀ n : ℕ, ∀ hn : 0 < n, ∀ m : ℕ, 0 < m →
      Listing.overhead t.short (7*t.K) n m hn ≤ T*(n*digits n+m*digits m) :=
  t.short_ok.outer (Nat.mul_pos (by decide) t.positive)

end Family

theorem constructed :
    ∃ t : Family, ∀ n : ℕ, ∀ hn : 0 < n, ∀ ε : ℝ, 0 < ε → ε < 1 →
      let m := precision ε
      (t.program n m hn).Valid m t.budget ε := by
  obtain ⟨t⟩ := family
  exact ⟨t,fun _ hn _ he _ => t.correct hn (precision_spec he)⟩

end Sandwich

end UnitaryQFT.Preprocessing.Wired
