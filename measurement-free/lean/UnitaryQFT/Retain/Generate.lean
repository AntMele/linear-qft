import UnitaryQFT.Retain.Local

/-! We apply the two retained phases to the actual comparison circuit. Every shift shares its single call to the two layers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Retain

open Twirl Layer Outer Calibration Words Shifts
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}


open Correction (tol)
open Filter
open Dyadic (wordWidth pairIndex)
variable {u : Layer.Settings}

def denom (u : Layer.Settings) := Banks.divisor u + Wide.divisor u.product
def divisor (u : Layer.Settings) := 2*denom u
def cost (u : Layer.Settings) := Banks.cost u + 8*Wide.cost u.product + 1726

theorem positive (u : Layer.Settings) : 0 < divisor u := by
  have := Banks.positive u
  unfold divisor denom
  omega

structure Ready (u : Layer.Settings) (p : ℕ) : Prop where
  banks : Banks.Ready u p
  error : tol (Banks.divisor u) p + 2*tol (Wide.divisor u.product) p ≤ tol (divisor u) p

theorem ready (u : Layer.Settings) : ∀ᶠ p in atTop, Ready u p := by
  have hd : 0 < denom u := by have := Banks.positive u;unfold denom;omega
  filter_upwards [Banks.ready u,Correction.absorb (denom u) 2 0 hd] with p hf ht
  have hw := Correction.mono (Banks.positive u) (Nat.le_add_right _ (Wide.divisor u.product)) p
  have hv := Correction.mono (Wide.positive u.product) (Nat.le_add_left _ (Banks.divisor u)) p
  refine ⟨hf,?_⟩
  unfold divisor denom at *
  linarith [Correction.pos (Banks.divisor u+Wide.divisor u.product) p]

def generate (f : Ready u p) :=
  localCircuit (Banks.generate f.banks) (retained (Wide.generate f.banks.words.wide))

theorem verified (f : Ready u p) :
    Size (generate f) (cost u*2^p) ∧
    Close (generate f) (multiplex (Taylor.localPart (near (wordWidth p) (count p))
      (comparisonBlock (wordWidth p) (pairIndex p)))) (tol (divisor u) p) := by
  obtain ⟨hc,he⟩ := Banks.verified f.banks
  have hp := f.banks.words.wide.width_ok.large
  have ht := Outer.packed hp
  let v : Products (wordWidth p) (count p) (tol (Wide.divisor u.product) p)
      (Wide.cost u.product*2^p) := Wide.generate f.banks.words.wide
  refine ⟨(local_size hc (size v)).mono ?_, (local_ok he (correct (Dyadic.word_even _) v)).mono f.error⟩
  rw [←show count p = 2*(pairIndex p+1) from rfl,ht,cost]
  have h : 0 < 2^p := by positivity
  ring_nf
  omega

end Retain

end UnitaryQFT.Preprocessing.Wired
