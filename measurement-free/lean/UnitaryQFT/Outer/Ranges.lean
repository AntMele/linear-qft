import UnitaryQFT.Outer.Arity

/-! The same number of pairs accommodates the pivot sampler and keeps the exponent of the mean within the range of the inverse-power tables. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Outer

open Inner Encoder Arguments Pivots Calibration Payloads
open Filter Product.Cyclic.Fixed
variable {z : Setup} {p q s n C j b : ℕ}


structure Ready (z : Setup) (C p : ℕ) : Prop where
  large : 16 ≤ p
  divisor_ok : 2*divisor (Seed.exponent C) ≤ p+1
  cap : totalCap z.reader*z.group^2 ≤ p
  readers : totalCap z.reader + 1 ≤ p
  pairs : z.group*3*(p+2) ≤ count p

theorem ready (z : Setup) (C : ℕ) : ∀ᶠ p in atTop, Ready z C p := by
  filter_upwards [many (z.group*3),eventually_ge_atTop (16+2*divisor (Seed.exponent C)+
    totalCap z.reader*z.group^2 + totalCap z.reader + 1)] with p h hp
  exact ⟨by omega,by omega,by omega,by omega,h⟩

namespace Ready

variable (h : Ready z C p)
include h

theorem side_le : side C p ≤ p+1 :=
  (Nat.le_mul_of_pos_left _ (divisor_pos _)).trans (subword_bounds h.divisor_ok).2.1

theorem space : z.Room (count p) (side C p) := by
  have hs : Nat.clog 2 (side C p) ≤ p+1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (h.side_le.trans Nat.lt_two_pow_self.le)
  refine ⟨le_trans (by decide : 1 ≤ 2) (subword_bounds h.divisor_ok).1,?_⟩
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_left _ (by omega : Nat.clog 2 (side C p)+1 ≤ p+2)).trans h.pairs

theorem dense : (totalCap z.reader:ℝ) ≤
    (2*Dyadic.wordWidth p:ℕ)*density z.choice.group := by
  have hg : 0 < (z.choice.group:ℝ) := by exact_mod_cast z.positive
  rw [density,mul_one_div,le_div_iff₀ (pow_pos hg _)]
  have he := h.cap.trans (by have := word_bound p; omega : p ≤ 2*Dyadic.wordWidth p)
  exact_mod_cast he

theorem mean_count : Arguments.exponent z.reader (count p) ≤ 2^p := by
  have hn := (dimension_bound z.reader (positive p)).2.2.1
  have hw : totalCap z.reader + 1 ≤ Dyadic.wordWidth p :=
    h.readers.trans (by have := word_bound p;omega)
  apply le_trans _ ((Nat.mul_le_mul_right _ hw).trans_eq (packed h.large))
  rw [add_mul,one_mul,Arguments.exponent]
  omega

theorem gate_count (j : ℕ) : costFactor z.reader C j * count p * (side C p+1) ≤
    costFactor z.reader C j * 2^p := by
  rw [mul_assoc,←packed h.large,mul_comm (Dyadic.wordWidth p)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := h.side_le; have := word_bound p;omega))

theorem precision : 2^p/z.group^2 ≤ 2*Dyadic.wordWidth p * (limit z.group (count p)+1) := by
  have he := (z.precision_bounds (count p) (Dyadic.wordWidth p)).1
  rw [mul_comm,packed h.large] at he
  apply (Nat.div_le_div_right he).trans
  rw [Nat.mul_div_cancel_left _ (pow_pos (show 0 < z.group from z.positive) _)]
  rw [mul_assoc]
  unfold Setup.precision
  omega

end Ready

end Outer

end UnitaryQFT.Preprocessing.Wired
