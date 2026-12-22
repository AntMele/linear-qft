import UnitaryQFT.Strips.Weights

/-! Subtracting the terms with only short factors recovers the residual. Each remaining term has enough weight in its exponent to pay for its description. -/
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

open scoped Classical

abbrev Entry (p k : ℕ) := Σ j : Word (k+1), Sequence p j.val

def amount (b : ℕ) (u : Entry p k) := debit k b u.2

def effect (h b d n : ℕ) (u : Entry p k) : ℂ :=
  if exceptional d u.2 then weight k h b u.2 * mass k n u.1.val else 0

def ordinary (p k h b : ℕ) := base p k h b / 2^b

def rest (p k h b d n : ℕ) := full k n (value p k h b) - low k n (ordinary p k h b) d

variable (q : Ready p k h b d)
include q

theorem fixed_degree (n : ℕ) (y : Word (k+1)) :
    ∑ u : Sequence p y.val, effect h b d n (k:=k) ⟨y,u⟩ =
      term k n (value p k h b) y.val -
        (if y.val < d then term k n (ordinary p k h b) y.val else 0) := by
  let j := y.val
  let c : Sequence p j := fun _ => none
  let f := fun u : Sequence p j => weight k h b u * mass k n j
  have hc : f c = term k n (ordinary p k h b) j := by
    simp [f,c,weight,term,ordinary,atom,div_pow]
  have ha : ∑ u, f u = term k n (value p k h b) j := by
    unfold f;rw [←sum_mul,power_sum q];rfl
  change _ = term k n _ j - if j < d then term k n _ j else 0
  have hc' : (∑ u, if u = c then f u else 0) = f c := by simp
  rw [←ha,←hc]
  by_cases hj : j < d
  · rw [if_pos hj,←hc',←sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    have he : exceptional d u ↔ u ≠ c := or_iff_right (Nat.not_le.mpr hj)
    by_cases h' : u = c
    · simp [effect,h',c,j,exceptional,show y.val < d from hj]
    · simp only [effect,if_neg h',if_pos (he.mpr h'),sub_zero];rfl
  · rw [if_neg hj,sub_zero]
    exact sum_congr rfl fun u _ => if_pos (show exceptional d u from Or.inl (le_of_not_gt hj))

omit q in
theorem firstTerms (hn : n < l) (d k : ℕ) (z : ℂ) :
    ∑ j ∈ range l, (if j < d then term k n z j else 0) = low k n z d := by
  rw [←sum_filter]
  symm
  unfold low
  symm
  apply sum_subset (by intro j hj;exact mem_range.mpr (mem_filter.mp hj).2)
  intro j hj hj'
  have hu : n < j := by
    by_contra! ht
    exact hj' (mem_filter.mpr ⟨mem_range.mpr (by omega),mem_range.mp hj⟩)
  rw [term,mass_zero hu,mul_zero]

theorem sum_effect (hn : n ≤ 2^k) :
    ∑ u : Entry p k, effect h b d n u = rest p k h b d n := by
  have hh : n < 2^(k+1) := by rw [pow_succ];have := Nat.lt_two_pow_self (n:=k);omega
  rw [Fintype.sum_sigma]
  simp only [fixed_degree q, sum_sub_distrib]
  rw [Series.Parts.word_sum (term k n (value p k h b)),
    show (∑ j ∈ range (2^(k+1)), term k n (value p k h b) j) = full k n _ from low_saturates _ _ hh,
    Series.Parts.word_sum (fun j => if j < d then term k n (ordinary p k h b) j else 0),
    firstTerms hh]
  rfl

end

end Strips

end UnitaryQFT.Preprocessing.Wired
