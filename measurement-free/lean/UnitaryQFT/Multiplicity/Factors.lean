import UnitaryQFT.Multiplicity.Shape
import UnitaryQFT.Product.DigitWeight

/-! Reordering the reciprocal factors counts each 1/(j+1) once for every group whose list reaches that position. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}


theorem prod_prefix {M : Type} [CommMonoid M] (f : ℕ → M) (h : i ≤ K) :
    (∏ j : Fin K, if j.val < i then f j.val else 1) = ∏ j ∈ range i, f j := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < i then f j else 1),←prod_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  omega

theorem factors {M : Type} [CommMonoid M] (f : ℕ → M)
    {x : Fin g → ℕ} (h : ∑ i, x i ≤ K) :
    (∏ j : Fin K, f j.val ^ height x j.val) =
      ∏ i, ∏ j ∈ range (x i), f j := by
  calc
    _ = ∏ j : Fin K, ∏ i, if j.val < x i then f j.val else 1 := by
      exact prod_congr rfl fun j _ => by rw [← prod_filter, prod_const, height]
    _ = ∏ i, ∏ j : Fin K, if j.val < x i then f j.val else 1 := prod_comm
    _ = _ := prod_congr rfl fun i _ => prod_prefix f ((entry_le x i).trans h)

theorem factorials {x : Fin g → ℕ} (h : ∑ i, x i ≤ K) :
    (∏ j : Fin K, (1/((j.val+1:ℕ):ℂ)) ^ height x j.val) =
      ∏ i, 1 / (↑(x i).factorial : ℂ) := by
  rw [factors (fun j => 1/((j+1:ℕ):ℂ)) h]
  simp only [prod_div_distrib,prod_const_one,←Nat.cast_prod,prod_range_add_one_eq_factorial]

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
