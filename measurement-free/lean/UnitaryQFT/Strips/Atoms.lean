import UnitaryQFT.Strips.Magnitude

/-! A short factor uses the dyadic center. A long factor asks for one signed digit of the residual. Each choice carries a number of fair bits to be accounted for at the end. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}

open Digits
noncomputable section

abbrev Pick (p : ℕ) := Option (Digit p)
abbrev Sequence (p j : ℕ) := Fin j → Pick p

def price (k b : ℕ) : Pick p → ℕ
  | none => b
  | some v => delay p k + (v.2.val+1)

def atom (k h b : ℕ) : Pick p → ℂ
  | none => base p k h b / 2^b
  | some v => contribution (prepare (k+h) p).out.correction (2^p) v / 2^delay p k

def debit (k b : ℕ) (u : Sequence p j) := ∑ i, price k b (u i)

def weight (k h b : ℕ) (u : Sequence p j) := ∏ i, atom k h b (u i)

def exceptional (d : ℕ) (u : Sequence p j) : Prop :=
  d ≤ j ∨ u ≠ fun _ => none

def rate : ℝ := 4/3

theorem rate_ge : 1 ≤ rate := by unfold rate; norm_num

theorem rate_bound (j : ℕ) : (2:ℝ)^j ≤ rate^(3*j) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by unfold rate;norm_num) _

variable (q : Ready p k h b d)
include q

theorem atom_sum : ∑ v : Pick p, atom k h b v = value p k h b := by
  rw [Fintype.sum_option]
  simp only [atom,←sum_div,Digits.signed (adjustment_small q) (le_refl _)]
  rfl

theorem power_sum (j : ℕ) :
    ∑ u : Sequence p j, weight k h b u = (value p k h b)^j := by
  rw [←atom_sum q]
  simpa only [weight,prod_const,card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (κ:=fun _ => Pick p) (fun _ : Fin j => atom k h b)).symm

theorem debit_degree (u : Sequence p j) : b*j ≤ debit k b u := by
  rw [show b*j = ∑ _ : Fin j, b by simp [mul_comm]]
  refine sum_le_sum fun i _ => ?_
  cases u i
  · exact le_rfl
  · simp only [price];have := (lengths q).2;have := q.width;omega

theorem expensive {u : Sequence p j} (hu : exceptional d u) : 95*p ≤ debit k b u := by
  rcases hu with hu|hu
  · exact le_trans (by have := q.degree;omega : 95*p ≤ b*d)
      ((Nat.mul_le_mul_left b hu).trans (debit_degree q _))
  have hs : ∃ i, u i ≠ none := by
    by_contra! hv
    exact hu (funext hv)
  obtain ⟨i,hi⟩ := hs
  refine le_trans ?_ (single_le_sum (f:=fun r => price k b (u r))
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  change 95*p ≤ price k b (u i)
  cases h' : u i with
  | none => exact (hi h').elim
  | some v => exact (lengths q).2.trans (Nat.le_add_right _ _)

end

end Strips

end UnitaryQFT.Preprocessing.Wired
