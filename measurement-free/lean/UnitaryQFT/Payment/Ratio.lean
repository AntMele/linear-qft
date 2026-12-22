import UnitaryQFT.Payment.Summation

/-! The outer three bits select either the constant term or one sampled term. The two diagonal operations reuse the same random choices on opposite sides of the retained transform. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Payment

open Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

abbrev Tags (c : Compact.Machine) (p : ℕ) := Word 3 × Sample c p

noncomputable section

def before (h : Aligned.Ready c p) (X : Streams) (z : Tags c p) : ℂ :=
  let v := proposal z.2.1
  let a := data X v.1 z.2.2.1
  if z.1 = 0 then
    if allowed h z.2.1 then Checks.test true a * probability a z.2.2.2 *
      Quotients.expression c v.2 else 0
  else 1

def after (Y : Streams) (z : Tags c p) : ℂ :=
  if z.1 = 0 then Checks.test false (data Y (proposal z.2.1).1 z.2.2.1) else 1

def scalar (h : Aligned.Ready c p) (X Y : Streams) :=
  avg (fun z : Tags c p => before h X z * after Y z)

theorem scalar_eq (h : Aligned.Ready c p) (X Y : Streams) :
    scalar h X Y = (avg (selected h (contribution X Y)) + 7)/8 := by
  rw [scalar,avg_pairs]
  have he (u : Word 3) : avg (fun s : Sample c p => before h X (u,s) * after Y (u,s)) =
      if u = 0 then avg (selected h (contribution X Y)) else 1 := by
    by_cases hu : u = 0
    · rw [if_pos hu]
      apply congrArg avg
      funext s
      simp only [before,after,hu,ite_true,selected,contribution]
      split <;> simp
    · simp [before,after,hu,avg_constant]
  simp only [he,Checks.toss,mul_one]

theorem scalar_error (h : Aligned.Ready c p) (X Y : Streams) :
    ‖scalar h X Y - (7/8:ℂ)*Distant.sumKept p X Y‖ ≤ (1:ℝ)/2^Quotients.limit p := by
  have he : scalar h X Y - (7/8:ℂ)*Distant.sumKept p X Y =
      (avg (selected h (contribution X Y)) - 7 * ∑ x, Distant.kept p X Y x)/8 := by
    rw [scalar_eq,Distant.sumKept]
    ring
  rw [he,norm_div,Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 8)).trans (sum_error h X Y)

open BitPairs

theorem scalar_bound (h : Aligned.Ready c p)
    (hp : q*r = 2^p) (hw : q = Dyadic.wordWidth p)
    (a : Shift (q*r)) (x y : Word (q*r)) :
    ‖scalar h (input a x) (outputBits a y) -
      (7/8:ℂ)*Complex.exp (Taylor.combined (UnitaryQFT.residual q r) a y x)‖ ≤
      4/(2:ℝ)^(16*2^p) := by
  have he : 16*2^p ≤ Quotients.limit p := by rw [Quotients.limit,pow_add];omega
  have hh : (1:ℝ)/2^Quotients.limit p ≤ 1/2^(16*2^p) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((7/8:ℂ)*Distant.sumKept p (input a x) (outputBits a y)) _).trans ?_
  rw [←mul_sub,norm_mul]
  have hw' : ‖(7/8:ℂ)‖ ≤ 1 := by rw [norm_div,Complex.norm_ofNat,Complex.norm_ofNat];norm_num
  refine (add_le_add ((scalar_error h _ _).trans hh) (mul_le_mul hw'
    (Distant.verified h hp hw a x y) (norm_nonneg _) zero_le_one)).trans ?_
  exact le_of_eq (by ring)
end

end Payment

end UnitaryQFT.Preprocessing.Wired
