import UnitaryQFT.Distant.Partition

/-! An extra weight of 2^(F/2) for each distant pair is affordable because its exponent exceeds F. The truncation at 64 P / F distant slots will use up precisely this extra weight. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Distant

open Probes BitPairs Aligned Multiplicity Grouped
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


def liftAt (p : ℕ) := cut p / 2

theorem twice_lift (p : ℕ) : 2*liftAt p = cut p := by
  refine Nat.two_mul_div_two_of_even ?_
  unfold cut
  exact (even_two (α:=ℕ)).pow_of_ne_zero (by unfold Select.cutoff;omega)

theorem lift_large (hp : 2 ≤ p) : 128*p ≤ liftAt p := by
  have hh : 256*p ≤ cut p := by
    refine le_trans ?_ (Select.threshold (p:=p) (by omega))
    have ht : 256 ≤ (p+2)^4 := Nat.pow_le_pow_left (by omega : 4 ≤ p+2) 4
    have hu := Nat.mul_le_mul_right p ht
    exact hu.trans ((Nat.mul_le_mul_left ((p+2)^4)
      (show p ≤ (p+2)^2 by nlinarith)).trans_eq (pow_add (p+2) 4 2).symm)
  have := twice_lift p
  omega

theorem fee {x : Counts p} (h : globalSlots p < far x) :
    Quotients.limit p ≤ liftAt p * far x := by
  have ht := Nat.lt_mul_of_div_lt (show 64*2^p / cut p < far x from h) (by unfold cut; positivity)
  rw [←twice_lift,mul_comm (far x),mul_assoc] at ht
  rw [Quotients.limit,pow_add]
  omega

theorem far_ticket (hp : 2 ≤ p) (X Y : Streams) (x : Label p) :
    (2:ℝ)^liftAt p * ‖(Window.globalPart p).effect X Y x‖ ≤ 1/2^(128*p) := by
  rw [Window.effect,Window.globalPart,ticket]
  dsimp only
  split
  · next hv =>
    have hd := distant hv
    have hh := twice_lift p
    have he := lift_large hp
    have hb : liftAt p + 128*p ≤ distance x := by omega
    rw [norm_mul,sign_unit,one_mul,BitPairs.pair]
    split <;> split <;> simp only [mul_zero,mul_one,norm_zero,norm_div,norm_one,norm_pow,
      Complex.norm_ofNat]
    · rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        ←pow_add]
      exact pow_le_pow_right₀ (by norm_num) hb
    all_goals positivity
  · simp

theorem far_sum (hp : 2 ≤ p) (X Y : Streams) :
    (2:ℝ)^liftAt p * ‖longSum p (Dyadic.wordWidth p) X Y‖ ≤ 2^labelCost p/2^(128*p) := by
  unfold longSum
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (2:ℝ)^liftAt p)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => far_ticket hp X Y x)).trans ?_
  rw [sum_const,card_univ,label_card,nsmul_eq_mul]
  push_cast
  rw [←mul_div_assoc,mul_one]

end Distant

end UnitaryQFT.Preprocessing.Wired
