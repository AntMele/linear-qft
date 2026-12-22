import UnitaryQFT.BitPairs.Family

/-! Every admissible label contributes at most 2^(-128p). Even summing over all the labels leaves room for the exponential weight used to bound the Taylor tail. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace BitPairs

open Taylor
variable {p q r a b s t i j w n G F H P d m u k N : ℕ}


def labelCost (p : ℕ) := 2*p+2

theorem label_card (p : ℕ) : Fintype.card (Label p) = 2^labelCost p := by
  simp [Label,Kind,Word,ZMod.card,labelCost,pow_add,two_mul]
  ring

theorem valid_gap (hq : 0 < q) {x : Label p} {short : Bool}
    (h : valid q F short s t x = true) : q/2+2 ≤ distance x := by
  have hh := (Bool.and_eq_true _ _).mp h
  exact (gap hq ((Bool.and_eq_true _ _).mp hh.2).1).2

theorem sign_unit (v : Kind) : ‖sign v‖ = 1 := by unfold sign;split <;> simp

theorem norms (short : Bool) (x : Label p) (F s t : ℕ) (X Y : Streams) :
    ‖ticket (Dyadic.wordWidth p) F short s t X Y x‖ ≤ 1/(2:ℝ)^(128*p) := by
  unfold ticket
  split
  · next h =>
    have hv := valid_gap (by unfold Dyadic.wordWidth;positivity) h
    have hu := (Dyadic.word_range p).1
    rw [←pow_succ',Nat.clog_pow _ _ (by decide)] at hu
    have hw : 128*p ≤ distance x := by omega
    rw [norm_mul,sign_unit,one_mul,pair]
    split <;> split <;> simp only [mul_zero,mul_one,norm_zero,norm_div,norm_one,norm_pow,
      Complex.norm_ofNat]
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hw)
    all_goals positivity
  · rw [norm_zero];positivity

theorem tiny (short : Bool) (F s t : ℕ) (X Y : Streams) :
    ‖∑ x : Label p, ticket (Dyadic.wordWidth p) F short s t X Y x‖ ≤
      (2:ℝ)^labelCost p / 2^(128*p) := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun x _ => norms short x F s t X Y)).trans ?_
  rw [sum_const,card_univ,label_card,nsmul_eq_mul]
  push_cast
  rw [← mul_div_assoc,mul_one]

theorem family_le (X Y : Streams) (j : Grp p) :
    ‖family p (Dyadic.wordWidth p) X Y j‖ ≤ 2^labelCost p / (2:ℝ)^(128*p) := by
  rw [family,extend]
  cases (numbering p).symm j with
  | inl i => exact tiny true _ _ _ _ _
  | inr i =>
    simp only [Sum.elim_inr]
    split
    · exact tiny false _ _ _ _ _
    · rw [norm_zero];positivity

theorem budget (hp : 2 ≤ p) (X Y : Streams) (j : Grp p) :
    2^(64*p) * (8 * ‖family p (Dyadic.wordWidth p) X Y j‖) ≤ 1/(2:ℝ)^(28*p) := by
  have hb : (2:ℝ)^(64*p + (3+labelCost p) + (28*p)) ≤ 2^(128*p) :=
    pow_le_pow_right₀ (by norm_num) (by unfold labelCost;omega)
  simp only [pow_add] at hb
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (family_le X Y j)
    (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ (2:ℝ)^(64*p))).trans ?_
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_num at hb
  exact hb

end BitPairs

end UnitaryQFT.Preprocessing.Wired
