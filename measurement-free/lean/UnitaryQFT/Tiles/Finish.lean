import UnitaryQFT.Tiles.Calibrate

/-! Apply the coherent average and cancel its overlap. Both the additional gate count and the additional error depend only on the width of the transform. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}


open Filter Outer Layer
open Dyadic (wordWidth pairIndex)
open Correction (tol)
variable {u : Correction.Settings}

def denominator (u : Correction.Settings) := 2*Wide.divisor u
theorem positive (u : Correction.Settings) : 0 < denominator u := by
  have := Wide.positive u
  unfold denominator;omega

structure Ready (u : Correction.Settings) (p : ℕ) : Prop where
  wide : Wide.Ready u p
  error : overhead u p ≤ tol (denominator u) p

theorem ready (u : Correction.Settings) : ∀ᶠ p in atTop, Ready u p := by
  let d := Wide.divisor u
  have hd := Wide.positive u
  filter_upwards [Wide.ready u, Correction.absorb d (repeats u+4) 2 hd] with p hf he
  refine ⟨hf,le_trans ?_ he⟩
  have hu := Correction.mono (by decide : 0 < 1) hd p
  have hh : (1:ℝ) ≤ (2^p:ℝ)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hr : (repeats u:ℝ)+4 ≤ 2^(repeats u+4) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=repeats u+4)).le
  unfold overhead
  calc
    _ ≤ (repeats u:ℝ)*((2:ℝ)^p)^2 * tol d p + 2^2*((2:ℝ)^p)^2 * tol d p := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hh)
          (Correction.pos _ _).le
      · exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ = ((repeats u:ℝ)+4)*(2^p)^2*tol d p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity))
      (Correction.pos _ _).le

abbrev widthOf (p : ℕ) := wordWidth p*count p
abbrev Input (p : ℕ) := Retain.WithShifts (widthOf p)
noncomputable def targetBlock (p : ℕ) :=
  multiplex (correctedTerm (near (wordWidth p) (count p))
    (UnitaryQFT.residual (wordWidth p) (count p)) (comparisonBlock (wordWidth p) (pairIndex p)))

def finish (f : Ready u p) (c : Circuit (Input p)) :=
  adjust (wordOrder (widthOf p)) f.wide (pairIndex p) (Retain.mean c)

theorem verified (f : Ready u p) {c : Circuit (Input p)}
    (hs : Size c g) (hc : Close c (targetBlock p) δ) :
    Size (finish f c) (g+(18+budgetCost u)*2^p) ∧
    Close (finish f c) (targetScale • qft (widthOf p)) (δ+tol (denominator u) p) := by
  have hp := f.wide.width_ok.large
  have hw : widthOf p = 2^p := Outer.packed hp
  have hm : pairIndex p ≤ 2^p := by
    have := count_le hp
    unfold count at this
    omega
  constructor
  · refine (adjust_size (wordOrder _) f.wide (pairIndex p) (Retain.mean_size hs)).mono ?_
    rw [hw,add_mul,add_assoc]
  · have he := Retain.scaled_ok (k:=pairIndex p) (Dyadic.word_even _) hc
    exact (adjust_ok (wordOrder _) f.wide hm (qft_iso _) he).mono
      (add_le_add_left f.error δ)

end Tiles

end UnitaryQFT.Preprocessing.Wired
