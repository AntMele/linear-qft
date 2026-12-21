import UnitaryQFT.Circuit.Amplify
import Mathlib.Algebra.Order.Floor.Semifield

/-! The final sign selector has a fixed rational cutoff. Binary long division uses one doubling, comparison and conditional subtraction per output bit. The running remainder has at most 22 bits. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix

open LinearQFT.Compiler
abbrev numer := 2798905
abbrev denom := 3500658

def digit (v : ℕ × List Bool) : ℕ × List Bool :=
  let u := 2*v.1
  let b := decide (denom ≤ u)
  (if b then u-denom else u,b :: v.2)

def divBits (m : ℕ) := (List.range m).foldl (fun v _ => digit v) (numer,[])

theorem divStep (m : ℕ) : divBits (m+1) = digit (divBits m) := by
  simp [divBits,List.range_succ]

theorem quotient (m : ℕ) : Sign.round m factor = numer * 2^m / denom := by
  have he : (factor+1)*(2:ℝ)^m/2 = ((↑(numer*2^m) : ℝ) / ↑denom) := by
    norm_num [factor,numer,denom]
    ring
  rw [Sign.round,he,Nat.floor_div_natCast,Nat.floor_natCast]

theorem lt_unit (m : ℕ) : Sign.round m factor < 2^m := by
  rw [quotient,Nat.div_lt_iff_lt_mul (by decide : 0 < denom),mul_comm _ denom]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem divBits_spec (m : ℕ) :
    (divBits m).1 = numer * 2^m % denom ∧ (divBits m).2.length = m ∧
    ∀ i, ((divBits m).2[i]?).getD false = (numer * 2^m / denom).testBit i := by
  induction m with
  | zero =>
    refine ⟨by decide,rfl,fun i => ?_⟩
    rw [show numer * 2^0 / denom = 0 by decide]
    simp [divBits]
  | succ m ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    rw [divStep,pow_succ,←mul_assoc]
    simp only [digit,h₁,List.length_cons,h₂,true_and,decide_eq_true_eq]
    generalize he : numer*2^m = u at *
    refine ⟨?_,fun i => ?_⟩
    · unfold denom
      split <;> omega
    · cases i with
      | zero =>
        rw [Nat.testBit_zero]
        simp only [List.getElem?_cons_zero,Option.getD_some]
        apply decide_eq_decide.mpr
        unfold denom
        omega
      | succ i =>
        rw [Nat.testBit_succ,List.getElem?_cons_succ,h₃]
        congr 1
        unfold denom
        omega

def thresholdBits (m : ℕ) : Array Bool := (divBits m).2.toArray

theorem cut (m i : ℕ) : ((thresholdBits m)[i]?).getD false = (Sign.round m factor).testBit i := by
  rw [thresholdBits,List.getElem?_toArray,quotient,(divBits_spec m).2.2]

theorem step_bound (m : ℕ) : 2*(divBits m).1 < 2^23 ∧ (divBits m).2.length = m := by
  obtain ⟨ha,hb,_⟩ := divBits_spec m
  rw [ha]
  exact ⟨by unfold denom;omega,hb⟩

end UnitaryQFT.Preprocessing.Amplifier
