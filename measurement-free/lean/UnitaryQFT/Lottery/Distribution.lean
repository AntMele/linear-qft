import UnitaryQFT.Gaps.Generate

/-! A finite distribution is determined by its point probabilities. Independent draws may have different output types and different acceptance conditions. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Lottery

open Compact Sampling Strips Digits
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


noncomputable section
open scoped Classical

variable [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

def probability (f : A → B) (ok : A → Bool) (y : B) :=
  avg (fun x => if ok x = true ∧ f x = y then 1 else 0)

theorem expand (f : A → B) (ok : A → Bool) (g : B → ℂ) :
    avg (fun x => if ok x then g (f x) else 0) = ∑ y, probability f ok y * g y := by
  simp only [probability,avg,div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [sum_comm]
  refine congrArg (· / (Fintype.card A:ℂ)) (sum_congr rfl fun x _ => ?_)
  cases ok x <;> simp

theorem avg_prod {X : I → Type} [∀ i, Fintype (X i)] (f : ∀ i, X i → ℂ) :
    avg (fun z : ∀ i, X i => ∏ i, f i (z i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_pi,Nat.cast_prod,prod_div_distrib,Fintype.prod_sum]

theorem independent {X Y : I → Type} [∀ i, Fintype (X i)]
    (f : ∀ i, X i → Y i) (ok : ∀ i, X i → Bool) (y : ∀ i, Y i) :
    probability (fun (z : ∀ i, X i) i => f i (z i)) (fun z => decide (∀ i, ok i (z i) = true)) y =
      ∏ i, probability (f i) (ok i) (y i) := by
  simp only [probability, ←avg_prod]
  apply congrArg avg
  funext z
  rw [Fintype.prod_ite_zero,prod_const_one]
  simp only [decide_eq_true_eq,funext_iff,forall_and]

omit [Fintype B] in
theorem uniform [DecidableEq A] (pack : B → A) (unpack : A → B)
    (h : Function.LeftInverse unpack pack) (y : B) :
    probability unpack (fun x => decide (pack (unpack x) = x)) y = 1/(Fintype.card A:ℂ) := by
  have he (x : A) : (pack (unpack x) = x ∧ unpack x = y) ↔ x = pack y := by
    constructor
    · rintro ⟨hl,hr⟩
      exact hl.symm.trans (congrArg pack hr)
    · rintro rfl
      simp [h y]
  simp [probability,avg,he]

end

end Lottery

end UnitaryQFT.Preprocessing.Wired
