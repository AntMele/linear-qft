import UnitaryQFT.Sandwich.Assemble

/-! A single constant in the exponent absorbs the errors of the retained transform, the coefficient circuit, the scalar truncation and the overlap normalization. -/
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

def power (u : Layer.Settings) := Retain.divisor u + Tiles.denominator u.product
def divisor (u : Layer.Settings) := 2*power u

theorem power_pos (u : Layer.Settings) : 0 < power u :=
  Nat.add_pos_left (Retain.positive u) _

theorem positive (u : Layer.Settings) : 0 < divisor u :=
  Nat.mul_pos (by decide) (power_pos u)

theorem estimate (u : Layer.Settings) :
    ∀ᶠ p in atTop, deviation u p ≤ tol (divisor u) p := by
  filter_upwards [Correction.absorb (power u) 2 0 (power_pos u)] with p hp
  have hr := Correction.mono (Retain.positive u)
    (Nat.le_add_right _ (Tiles.denominator u.product)) p
  have ht := Correction.mono (Tiles.positive u.product)
    (Nat.le_add_left _ (Retain.divisor u)) p
  have hh : 1/(2:ℝ)^(2^p) ≤ tol (power u) p := by
    simpa only [tol,Nat.div_one] using Correction.mono (by decide : 0 < 1) (power_pos u) p
  have hm : 1/(2:ℝ)^Quotients.limit p ≤ 1/(2:ℝ)^(2^p) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold deviation callError divisor
  refine le_trans ?_ hp
  unfold power at *
  linarith

structure Valid (u : Layer.Settings) (p : ℕ) : Prop where
  plan : Ready u p
  error : deviation u p ≤ tol (divisor u) p

theorem valid (u : Layer.Settings) : ∀ᶠ p in atTop, Valid u p := by
  filter_upwards [ready u,estimate u] with p h he using ⟨h,he⟩

theorem verified (h : Valid u p) :
    Size (scaled h.plan) (cost u*2^p) ∧
    Close (scaled h.plan) (targetScale • qft (Tiles.widthOf p)) (tol (divisor u) p) :=
  ⟨(scaled_verified h.plan).1,(scaled_verified h.plan).2.mono h.error⟩

end Sandwich

end UnitaryQFT.Preprocessing.Wired
