import UnitaryQFT.Sampling.Average

/-! The first six fair bits distinguish the constant term. Six more bits implement the factor 63 and the other prefix bits implement a dyadic weight. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sampling

open Digits Inverse Calibration Recenter Reciprocal
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

def silent (n : ℕ) (u : Word w) := u.val % 2^n = 0

instance (n : ℕ) (u : Word w) : Decidable (silent n u) := by unfold silent;infer_instance

theorem toss (x y : ℂ) : avg (fun u : Word 6 => if u = 0 then x else y) =
    (x+63*y)/64 := by
  have hh (u : Word 6) : (if u = 0 then x else y) = (if u = 0 then x-y else 0)+y := by
    split <;> ring
  simp only [avg_words,hh,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  push_cast
  ring

theorem silent_avg (hn : n ≤ w) (x : ℂ) :
    avg (fun u : Word w => if silent n u then x else 0) = x/2^n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let f (z : Word l × Word n) := if z.2 = 0 then x else (0:ℂ)
  have he (z : Word l × Word n) :
      f z = if silent n (joinEquiv l n z) then x else 0 := by
    rcases z with ⟨a,b⟩
    simp only [f,silent,join_apply,join_low,ZMod.val_eq_zero]
  rw [←avg_equiv (joinEquiv l n) f (fun u => if silent n u then x else 0) he,avg_pairs]
  dsimp only [f]
  rw [avg_constant,avg_words]
  simp

abbrev Test (w : ℕ) := Word 6 × Word w

def passed (n : ℕ) (u : Test w) := u.1 ≠ 0 ∧ silent n u.2

instance (n : ℕ) (u : Test w) : Decidable (passed n u) := by unfold passed;infer_instance

theorem test_avg (hn : n ≤ w) (x : ℂ) :
    avg (fun u : Test w => if passed n u then x else 0) = 63*x/2^(n+6) := by
  rw [avg_pairs]
  have he (u : Word 6) :
      avg (fun v : Word w => if passed n (u,v) then x else 0) =
        if u = 0 then 0 else x / 2^n := by
    by_cases h : u = 0
    · simp [h,passed,avg_constant]
    · simpa [passed,h] using silent_avg hn x
  simp only [he]
  rw [toss,pow_add]
  ring

end Sampling

end UnitaryQFT.Preprocessing.Wired
