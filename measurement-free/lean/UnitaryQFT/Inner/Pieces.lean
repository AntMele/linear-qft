import UnitaryQFT.Inner.Balance
import UnitaryQFT.Product.RemainderExpand

/-! Split the first operand into h-bit pieces. For each piece, only a window of 2h bits of the second operand enters the short product. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

variable {w h n : ℕ}

def lowCount (w h i : ℕ) := w-(h*i+2*h)
def leftShift (w h i : ℕ) := h*i+2*h-w

noncomputable def piece (h i : ℕ) (x : Word w) : Word (2*h) :=
  ((part h x.val i).val : Word (2*h))

noncomputable def window (h i : ℕ) (y : Word w) : Word (2*h) :=
  ↑(y.val/2^lowCount w h i * 2^leftShift w h i : ℕ)

noncomputable def pieces (h n : ℕ) (u : Shift w) : Input (Fin n) (2*h) :=
  (fun i => piece h i.val u.1,fun i => window h i.val u.2)

noncomputable def tail (h i : ℕ) (x y : Word w) : ℝ :=
  (2:ℝ)^(h*i)*(part h x.val i).val*(y.val%2^lowCount w h i:ℕ)/2^w

noncomputable def omitted (h n : ℕ) (u : Shift w) :=
  ∑ i : Fin n, tail h i.val u.1 u.2

theorem single (h i : ℕ) (x y : Word w) :
    χ (piece h i x * window h i y) * turn (tail h i x y) =
      turn ((2:ℝ)^(h*i)*(part h x.val i).val*y.val/2^w) := by
  let a := (part h x.val i).val
  let q := y.val/2^lowCount w h i
  let r := y.val%2^lowCount w h i
  have he : (2:ℝ)^leftShift w h i * 2^w = 2^(2*h) * 2^(h*i) * 2^lowCount w h i := by
    rw [←pow_add,←pow_add,←pow_add]
    congr 1; unfold leftShift lowCount; omega
  have hy : (y.val:ℝ) = r + (2:ℝ)^lowCount w h i * q := by
    exact_mod_cast (Nat.mod_add_div y.val (2^lowCount w h i)).symm
  unfold piece window tail
  rw [←Nat.cast_mul,χ_nat,←turn_add]
  push_cast
  congr 1
  change (a:ℝ)*(q*2^leftShift w h i)/2^(2*h) + 2^(h*i)*a*r/2^w = 2^(h*i)*a*y.val/2^w
  rw [hy]
  field_simp
  linear_combination (a:ℝ)*q*he

theorem expansion (x : Word w) (hc : w ≤ h*n) :
    ∑ i : Fin n, 2^(h*i.val)*(part h x.val i.val).val = x.val := by
  have he := word_decomposition h n (x.val : Word (h*n))
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt ((ZMod.val_lt x).trans_le
    (Nat.pow_le_pow_right (by decide) hc))] at he
  simp only [part_val,pow_mul]
  exact (Fin.sum_univ_eq_sum_range (fun i => (2^h)^i * wordDigit h x.val i) n).trans he

theorem split_phase (hc : w ≤ h*n) (u : Shift w) :
    ideal (pieces h n u) * turn (omitted h n u) = χ (u.1*u.2) := by
  have ht {ι : Type} (S : Finset ι) (f : ι → ℝ) :
      turn (∑ i ∈ S, f i) = ∏ i ∈ S, turn (f i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [sum_insert hi,prod_insert hi,turn_add,ih]
  unfold ideal dotProduct pieces omitted
  rw [χ_sum,ht,←prod_mul_distrib]
  simp only [single]
  rw [←ht,←sum_div,←sum_mul]
  have he := congrArg (Nat.cast : ℕ → ℝ) (expansion u.1 hc)
  push_cast at he
  rw [he,←Nat.cast_mul,←χ_nat,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

end Inner

end UnitaryQFT.Preprocessing.Wired
