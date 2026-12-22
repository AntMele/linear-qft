import UnitaryQFT.Banks.Connect

/-! At a dyadic width the two banks together use a linear number of gates and work bits. Their common error is exponentially small in that width. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Banks

open Twirl Layer Outer Calibration Words WordLayers
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}

open Correction (tol)
open Filter
open Dyadic (wordWidth pairIndex)
variable {u : Layer.Settings}


def denom (u : Layer.Settings) := Words.divisor u + Wide.divisor u.product
def divisor (u : Layer.Settings) := 2*denom u
def cost (u : Layer.Settings) := 18*(Words.cost u+8) + 2*Wide.cost u.product + 430

theorem positive (u : Layer.Settings) : 0 < divisor u := by
  have := Words.positive u
  unfold divisor denom
  omega

structure Ready (u : Layer.Settings) (p : ℕ) : Prop where
  words : Words.Ready u p
  error : 6*tol (Words.divisor u) p + 2*tol (Wide.divisor u.product) p ≤ tol (divisor u) p

theorem ready (u : Layer.Settings) : ∀ᶠ p in atTop, Ready u p := by
  have hd : 0 < denom u := by have := Words.positive u;unfold denom;omega
  filter_upwards [Words.ready u,Correction.absorb (denom u) 3 0 hd] with p hf ht
  have hw := Correction.mono (Words.positive u) (Nat.le_add_right _ (Wide.divisor u.product)) p
  have hv := Correction.mono (Wide.positive u.product) (Nat.le_add_left _ (Words.divisor u)) p
  refine ⟨hf,?_⟩
  unfold divisor denom at *
  linarith

def generate (f : Ready u p) : Circuit (Register (wordWidth p) (pairIndex p)) :=
  connect (pad (r:=pairIndex p+1) (Words.generate f.words)) (Wide.generate f.words.wide)

theorem verified (f : Ready u p) :
    Size (generate f) (cost u*2^p) ∧
    Close (generate f) (comparisonBlock (wordWidth p) (pairIndex p)) (tol (divisor u) p) := by
  obtain ⟨hc,he⟩ := Words.verified f.words
  have hp := f.words.wide.width_ok.large
  have hn := Dyadic.pack_size hp
  have hq : (pairIndex p+1)*wordWidth p ≤ 2^p := by
    rw [mul_comm,←hn]
    exact Nat.mul_le_mul_left _ (by omega)
  have hg := (pad_size (r:=pairIndex p+1) hc).mono
    (show _ ≤ (Words.cost u+8)*2^p by rw [add_mul (Words.cost u)];omega)
  refine ⟨(connect_size hg (Wide.generate f.words.wide)).mono ?_,?_⟩
  · rw [hn,cost]
    exact le_of_eq (by ring)
  · have hh : Close (pad (r:=pairIndex p+1) (Words.generate f.words))
        (transforms (wordWidth p) (pairIndex p)) (tol (Words.divisor u) p) := pad_ok he
    exact (connect_ok (Dyadic.word_even _) hh (Wide.generate f.words.wide)).mono f.error

end Banks

end UnitaryQFT.Preprocessing.Wired
