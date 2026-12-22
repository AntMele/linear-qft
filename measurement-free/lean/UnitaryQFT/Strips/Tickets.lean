import UnitaryQFT.Strips.Ordered
import UnitaryQFT.Strips.Time
import UnitaryQFT.Select.Shape

/-! An ordinary factor pays one bit to choose its type. A correction factor also pays for one signed digit address. Each selected row leaves enough bits for its address and its degrees. -/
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

def coins (p : ℕ) : Pick p → ℕ
  | none => 1
  | some _ => p+3

def calls : Factor p k → ℕ
  | none => 0
  | some u => ∑ i, coins p (u.2 i)

def count : Factor p k → ℕ
  | none => 0
  | some u => u.1.val

def apply3 (f : Factor p k → ℕ) : Row p k → ℕ
  | none => 0
  | some (.inl u) => f (some u)
  | some (.inr u) => f u.1+f u.2.1+f u.2.2

def points (z : ListOf m p k) := ∑ i, apply3 count (z i)
def picked (z : ListOf m p k) := ∑ i, if (z i).isSome then 1 else 0
def rolls (z : ListOf m p k) := ∑ i, apply3 calls (z i)

variable (q : Ready p k h b d)
include q

theorem count_le (u : Factor p k) : b*count u ≤ bill b u := by
  cases u with
  | none => simp [count,bill]
  | some v => exact debit_degree q v.2

theorem points_le (x : ListOf m p k) : b*points x ≤ total b x := by
  rw [points,total,mul_sum]
  refine sum_le_sum fun i _ => ?_
  cases x i with
  | none => simp [apply3,length]
  | some v =>
    cases v with
    | inl z => exact count_le q (some z)
    | inr z =>
      simp only [apply3,length,three,mul_add]
      exact Nat.add_le_add (Nat.add_le_add (count_le q _) (count_le q _)) (count_le q _)

theorem slots_of_cutoff {x : ListOf m p k} (ht : total b x ≤ 3*2^p) :
    points x ≤ d*Select.slots p := by
  have hp := q.large
  have hl := Nat.mul_le_mul_right (points x) q.degree
  have hh := Nat.mul_le_mul_left d ((points_le q x).trans ht)
  have he : p*Select.slots p ≥ 2^p := by
    unfold Select.slots
    have := Nat.mod_add_div (2^p) p
    have := Nat.mod_lt (2^p) (by omega : 0 < p)
    rw [mul_add,mul_one];omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
  nlinarith [Nat.mul_le_mul_left d he]

theorem coins_le (hb : 2 ≤ b) (u : Factor p k) : 2*calls u ≤ bill b u := by
  cases u with
  | none => simp [bill,calls]
  | some v =>
    simp only [calls,bill,amount,debit,mul_sum]
    refine sum_le_sum fun i _ => ?_
    cases v.2 i with
    | none => simp [coins,price,hb]
    | some w =>
      simp only [price,coins]
      have := (lengths q).2
      have := q.large
      omega

theorem paid (hb : 2 ≤ b) (z : ListOf m p k) : 2*rolls z ≤ total b z := by
  rw [rolls,total,mul_sum]
  refine sum_le_sum fun i _ => ?_
  cases z i with
  | none => simp [apply3,length]
  | some v =>
    cases v with
    | inl z => exact coins_le q hb (some z)
    | inr z =>
      simp only [apply3,length,three,mul_add]
      exact Nat.add_le_add (Nat.add_le_add (coins_le q hb _) (coins_le q hb _)) (coins_le q hb _)

theorem nonzero_cost {u : Entry p k} (hn : effect h b d n u ≠ 0) : 95*p ≤ amount b u := by
  apply expensive q
  by_contra he
  exact hn (if_neg he)

theorem one_factor {u : Factor p k} (hn : localTerm h b d n u ≠ 0) (hy : u ≠ none) :
    95*p ≤ bill b u := by
  cases u with
  | none => exact (hy rfl).elim
  | some v => exact nonzero_cost q hn

theorem active_cost {u : Row p k} (hn : part h b d n u ≠ 0) :
    95*p*(if u.isSome then 1 else 0) ≤ length b u := by
  cases u with
  | none => simp
  | some v =>
    simp only [Option.isSome_some,if_true,mul_one]
    cases v with
    | inl z =>
      apply nonzero_cost q (n:=n)
      intro he
      exact hn (by simp [part,he])
    | inr z =>
      have hz : z ≠ emptyRow := fun hh => hn (if_pos hh)
      simp only [part,if_neg hz,cubicTerm,ne_eq,div_eq_zero_iff,neg_eq_zero,mul_eq_zero,
        map_eq_zero,OfNat.ofNat_ne_zero,or_false,not_or] at hn
      simp only [length,three]
      by_cases h₁ : z.1 = none
      · by_cases h₂ : z.2.1 = none
        · have h₃ : z.2.2 ≠ none := fun h₃ => hz (Prod.ext h₁ (Prod.ext h₂ h₃))
          exact (one_factor q hn.2 h₃).trans (Nat.le_add_left _ _)
        · exact (one_factor q hn.1.2 h₂).trans
            ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
      · exact (one_factor q hn.1.1 h₁).trans
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem header_budget {z : ListOf m p k} {f : Fin m → ℕ} (hb : 2 ≤ b)
    (hn : amplitude h b d f z ≠ 0) :
    rolls z + 47*p*picked z ≤ total b z := by
  have hh : 95*p*picked z ≤ total b z := by
    rw [picked,total,mul_sum]
    refine sum_le_sum fun i hi => active_cost q (n:=f i) ?_
    exact fun he => hn (prod_eq_zero hi he)
  have := paid q hb z
  linarith

end

end Strips

end UnitaryQFT.Preprocessing.Wired
