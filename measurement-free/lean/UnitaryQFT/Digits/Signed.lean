import UnitaryQFT.Digits.Magnitude

/-! A digit specifies a coordinate, a sign and a position. Its phase is a power of i, so products require only addition modulo four. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Digits

open Calibration Calibration.Recenter BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a : ℕ}


abbrev Tags := Bool × Bool
abbrev Digit (p : ℕ) := Tags × Word p

def exponent (a : Tags) : ℕ := a.1.toNat + 2*a.2.toNat

def present (z : Gaussian) (n : ℕ) (a : Tags) (h : ℕ) : Bool :=
  let v := coordinate z a.1
  decide (a.2 = decide (v < 0)) && magnitude v.natAbs n h

noncomputable def contribution (z : Gaussian) (n : ℕ) (u : Digit p) : ℂ :=
  if present z n u.1 u.2.val then Complex.I^(exponent u.1) / 2^(u.2.val+1) else 0

theorem single {z : Gaussian} (h : ‖z.val n‖ ≤ 1/4) (hn : n ≤ 2^p) (a : Tags) :
    (∑ j : Word p, contribution z n (a,j)) =
      if a.2 = decide (coordinate z a.1 < 0) then
        Complex.I^(exponent a) * ((coordinate z a.1).natAbs:ℂ)/2^n else 0 := by
  by_cases ha : a.2 = decide (coordinate z a.1 < 0)
  · rw [if_pos ha,mul_div_assoc,←digits (fits h a.1) hn,
        ←Series.Parts.word_sum (piece _ _),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    cases hj : magnitude (coordinate z a.1).natAbs n j.val <;>
      simp [contribution,present,ha,hj,piece,div_eq_mul_inv]
  · simp [contribution,present,ha]

theorem signed {z : Gaussian} (h : ‖z.val n‖ ≤ 1/4) (hn : n ≤ 2^p) :
    ∑ u : Digit p, contribution z n u = z.val n := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,single h hn]
  simp only [coordinate,exponent,Bool.toNat_true,Bool.toNat_false,
    mul_one,mul_zero,add_zero,zero_add,Int.cast_natAbs,Gaussian.val,Gaussian.num]
  by_cases him : z.im < 0 <;> by_cases hre : z.re < 0 <;>
    simp [him,hre,abs_of_neg,abs_of_nonneg,le_of_not_gt,pow_succ] <;> ring

end Digits

end UnitaryQFT.Preprocessing.Wired
