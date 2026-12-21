import UnitaryQFT.Inner.Config

/-! For the inner batch it suffices to take logarithmically many chunks. We keep the number of chunks below their width. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}

open Calibration Payloads


namespace Setup

variable {z : Setup} {p C j : ℕ}

def threshold (z : Setup) := 32 + 5*totalCap z.reader + totalCap z.reader*z.group^2

structure Fits (z : Setup) (n s : ℕ) : Prop extends z.Room n s where
  minimal : z.threshold ≤ s
  few : n ≤ s

theorem Fits.small (h : z.Fits n s) : 5*totalCap z.reader ≤ s := by
  have ht := h.minimal
  unfold threshold at ht
  omega

theorem Fits.dense (h : z.Fits n s) (hB : s ≤ b) :
    (totalCap z.reader:ℝ) ≤ b*density z.choice.group := by
  have ht := h.minimal
  unfold threshold at ht
  have hg : 0 < (z.choice.group:ℝ) := by exact_mod_cast z.positive
  rw [density,mul_one_div,le_div_iff₀ (pow_pos hg _)]
  exact_mod_cast (show totalCap z.reader*z.group^2 ≤ b by omega)

theorem Fits.counter (h : z.Fits n s) :
    countWidth (5*(totalCap z.reader*n)) ≤ 2*(s+1) := by
  have ht := Nat.mul_le_mul h.small h.few
  have hy : s*s < 2^(2*(s+1)) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self)
      ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self)
  rw [countWidth,Nat.clog_le_iff_le_pow (by decide : 1 < 2),←Nat.mul_assoc]
  omega

theorem Fits.near (h : z.Fits n s) (hB : s ≤ b) :
    (Arguments.exponent z.reader n:ℝ) * (1/2^(16*b)) ≤ 1/64 := by
  have ht := h.minimal
  unfold threshold at ht
  have he := Nat.mul_le_mul (by omega : totalCap z.reader ≤ s) h.few
  have hd := dimension_bound z.reader h.nonempty
  have hv : Arguments.exponent z.reader n ≤ s*s+s := by
    unfold Arguments.exponent
    have := h.few; omega
  have hh : s*s+s ≤ 2^s*2^s+2^s*2^s :=
    Nat.add_le_add (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
      (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have hw : Arguments.exponent z.reader n*64 ≤ 2^(16*b) := by
    refine (Nat.mul_le_mul_right _ (hv.trans hh)).trans ?_
    rw [←pow_add,←two_mul,←pow_succ',show 64 = (2:ℕ)^6 by rfl,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast hw

theorem width_ge (C : ℕ) (hs : 16 ≤ s) :
    s ≤ 2*Dyadic.wordWidth (innerWidth C s) ∧
    16*divisor (Preprocessing.Seed.exponent C) ≤ innerWidth C s + 1 := by
  have hl := (Dyadic.word_range (innerWidth C s)).1
  rw [←pow_succ',Nat.clog_pow _ _ (by decide)] at hl
  have hh := inner_eq C (b:=s) (by omega)
  have he : s ≤ divisor (Preprocessing.Seed.exponent C)*s :=
    Nat.le_mul_of_pos_left _ (divisor_pos _)
  exact ⟨by omega,by rw [hh,mul_comm 16]; exact Nat.mul_le_mul_left _ hs⟩

end Setup

end Inner

end UnitaryQFT.Preprocessing.Wired
