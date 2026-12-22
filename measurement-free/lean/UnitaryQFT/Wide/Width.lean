import UnitaryQFT.Wide.Remainder
import UnitaryQFT.Correction.Generate

/-! The short width is twice the piece width. All wider denominators are separated from it by at least one piece, so a fixed expansion degree works for all pairs. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Wide

open BitPlans Inner Calibration
variable {w a h m n i j r k p g C D s t b : ℕ}


open Filter Outer

def den (C : ℕ) := divisor (Seed.exponent C)
def width (p : ℕ) := 2*Dyadic.wordWidth p
def chunk (C p : ℕ) := side C p / 2
def degree (C : ℕ) := 2048*den C
def blocks (C : ℕ) := 4096*den C

theorem degree_pos (C : ℕ) : 0 < degree C := by
  have hd := divisor_pos (Seed.exponent C)
  unfold degree den
  positivity

structure Width (C p : ℕ) : Prop where
  large : 16 ≤ p
  halves : side C p = chunk C p + chunk C p
  divides : side C p ∣ Dyadic.wordWidth p
  many : 24 ≤ chunk C p
  small : chunk C p + chunk C p < p
  enough : 96*p ≤ chunk C p / 2 * degree C
  bound : width p ≤ chunk C p * blocks C

theorem widths (C : ℕ) : ∀ᶠ p in atTop, Width C p := by
  filter_upwards [eventually_ge_atTop (100*den C+16)] with p hp
  have hd : 20 ≤ den C := by unfold den divisor;omega
  have hu : 2*divisor (Seed.exponent C) ≤ p+1 := by change 2*den C ≤ _;omega
  obtain ⟨_,hb,hc⟩ := subword_bounds hu
  obtain ⟨he,hv,ht⟩ := subword_packing hu
  change 2 ∣ side C p at he
  change den C * side C p ≤ p+1 at hb
  change p+1 < 2*den C*side C p at hc
  change Dyadic.wordWidth p ≤ 1024*den C*side C p at ht
  have hh : side C p = chunk C p + chunk C p := by
    exact (by rw [←two_mul,chunk,Nat.mul_div_cancel' he])
  have hl : 24 ≤ chunk C p := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*den C) (show side C p ≤ 46 by omega)
    rw [mul_right_comm _ _ 46] at this
    omega
  have hj : chunk C p + chunk C p < p := by
    have := (Nat.mul_le_mul_right (side C p) hd).trans hb
    omega
  refine ⟨by omega,hh,hv,hl,hj,?_,?_⟩
  · have hh' : side C p ≤ 6*(chunk C p/2) := by omega
    have h₀ : p ≤ 2*den C * side C p := by omega
    calc
      _ ≤ 96*(2*den C*(6*(chunk C p/2))) :=
        Nat.mul_le_mul_left _ (h₀.trans (Nat.mul_le_mul_left _ hh'))
      _ = chunk C p/2 * (1152*den C) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 1152 ≤ 2048))
  · exact (Nat.mul_le_mul_left 2 ht).trans_eq (by unfold blocks;rw [hh];ring)

namespace Width
variable (f : Width C p)
include f

theorem grid : chunk C p ∣ width p := by
  have hv := f.divides
  rw [f.halves] at hv
  exact dvd_mul_of_dvd_right ((dvd_add (dvd_refl _) (dvd_refl _)).trans hv) _

theorem ready (ha : chunk C p + chunk C p < places (width p) (chunk C p) i j) :
    Strips.Ready p (chunk C p + chunk C p) (excess (width p) (chunk C p) i j)
      (chunk C p/2) (degree C) := by
  obtain ⟨hl,hu⟩ := gap f.grid ha
  have h₀ := f.large
  have h₁ := f.many
  have h₂ := f.small
  have h₃ := (Dyadic.word_range p).2
  change excess (width p) (chunk C p) i j ≤ 2*Dyadic.wordWidth p at hu
  exact ⟨by omega,h₂.le,by omega,by omega,by omega,by omega,f.enough⟩

theorem rows : count p * 3 ≤ degree C * Select.slots p := by
  have hp := f.large
  have hb := word_bound p
  have hz : count p * 3 ≤ 2^p / p := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < p),←Outer.packed hp]
    rw [mul_assoc,mul_comm (Dyadic.wordWidth _)]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (hz.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (degree_pos _))

end Width

end Wide

end UnitaryQFT.Preprocessing.Wired
