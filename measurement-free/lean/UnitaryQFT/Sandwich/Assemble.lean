import UnitaryQFT.Sandwich.Run

/-! The corrected matrix requires the retained circuit once. The additional registers and gates are linear in the width, even before normalizing the comparison overlap. -/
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

structure Ready (u : Layer.Settings) (p : ℕ) : Prop where
  core : Retain.Ready u p
  series : Omitted.Ready u.product.machine p
  adjust : Tiles.Ready u.product p

theorem ready (u : Layer.Settings) : ∀ᶠ p in atTop, Ready u p := by
  filter_upwards [Retain.ready u,Omitted.available u.product.machine,Tiles.ready u.product]
    with p hc hs ha using ⟨hc,hs,ha⟩

theorem Ready.width (h : Ready u p) : Tiles.widthOf p = 2^p :=
  Outer.packed h.adjust.wide.width_ok.large

def call (h : Ready u p) := run h.series h.width (Retain.generate h.core)

def callCost (u : Layer.Settings) :=
  Retain.cost u + additional u.product.machine

noncomputable def callError (u : Layer.Settings) (p : ℕ) :=
  1/2^Quotients.limit p + tol (Retain.divisor u) p + 1/2^(2^p)

theorem call_verified (h : Ready u p) :
    Size (call h) (callCost u*2^p) ∧ Close (call h) (Tiles.targetBlock p) (callError u p) := by
  obtain ⟨hs,hc⟩ := Retain.verified h.core
  have he := comparison_contract (wordWidth p) (pairIndex p) (Dyadic.word_even p)
  unfold callCost
  rw [add_mul]
  exact ⟨size h.series h.width hs,
    correct (q:=wordWidth p) (r:=Outer.count p) h.series h.width rfl he hc⟩

def scaled (h : Ready u p) := Tiles.finish h.adjust (call h)

def cost (u : Layer.Settings) := callCost u + (18+Tiles.budgetCost u.product)

noncomputable def deviation (u : Layer.Settings) (p : ℕ) :=
  callError u p + tol (Tiles.denominator u.product) p

theorem scaled_verified (h : Ready u p) :
    Size (scaled h) (cost u*2^p) ∧
    Close (scaled h) (targetScale • qft (Tiles.widthOf p)) (deviation u p) := by
  rw [cost,add_mul]
  exact Tiles.verified h.adjust (call_verified h).1 (call_verified h).2

end Sandwich

end UnitaryQFT.Preprocessing.Wired
