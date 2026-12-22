import UnitaryQFT.Grouped.Rounded

/-! The three contributions come from the numerical coefficients, the total degree cutoff and the scalar Taylor remainders. The bound is uniform in the input, output and both shifts. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Grouped

open Multiplicity
variable {p g k m K j : ℕ}

noncomputable section


theorem precision (p : ℕ) :
    2*((2^p:ℝ)*(3/2^Quotients.limit p)) +
      (2/2^(64*2^p) + (2^p:ℝ)*(2/2^(64*2^p))*2) ≤ 1/2^(16*2^p) := by
  have he : Quotients.limit p = 32*2^p := by
    rw [Quotients.limit,pow_add,mul_comm];rfl
  have hb : (2:ℝ)^(4+p+16*2^p) ≤ 2^Quotients.limit p :=
    pow_le_pow_right₀ (by norm_num) (by rw [he];have := Nat.lt_two_pow_self (n:=p);omega)
  have hc : (2:ℝ)/2^(64*2^p) ≤ 2/2^Quotients.limit p :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by rw [he];omega))
  have hd : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  refine le_trans (b:=(2:ℝ)^(4+p)/2^Quotients.limit p) ?_ ?_
  · refine (add_le_add le_rfl (add_le_add hc (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℝ)^p)) (by norm_num : (0:ℝ) ≤ 2)))).trans ?_
    rw [pow_add]
    field_simp
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
    exact hb

theorem error (hp : 2 ≤ p) (hg : g < 2^p) {z : Fin g → ℂ} (h : Small p z) :
    ‖approximate p z - Complex.exp (∑ i, angle*z i)‖ ≤ 1/(2:ℝ)^(16*2^p) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
    (round_error hp hg h) ?_).trans (precision p))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (cut_error hp hg.le h) (expanded hp hg.le h))

open BitPairs Taylor

def arguments (p q : ℕ) (X Y : Streams) (j : Grp p) := 8 * family p q X Y j

theorem verified {c : Compact.Machine} (h : Aligned.Ready c p) {q r : ℕ}
    (hp : q*r = 2^p) (hw : q = Dyadic.wordWidth p)
    (a : Shift (q*r)) (x y : Word (q*r)) :
    ‖approximate p (arguments p q (input a x) (outputBits a y)) -
      Complex.exp (combined (residual q r) a y x)‖ ≤ 1/(2:ℝ)^(16*2^p) := by
  have hs : 2 ≤ p := le_trans (by decide) h.large
  have he : (∑ i, angle * arguments p q (input a x) (outputBits a y) i) =
      combined (residual q r) a y x := by
    rw [←decomposition h hp hw, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [angle,arguments]
    push_cast
    ring
  rw [←he]
  refine error hs h.counts.strict fun i => ?_
  subst q
  rw [arguments,norm_mul,Complex.norm_ofNat]
  exact BitPairs.budget hs _ _ _

end

end Grouped

end UnitaryQFT.Preprocessing.Wired
