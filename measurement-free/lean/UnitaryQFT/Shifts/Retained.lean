import UnitaryQFT.Shifts.Arguments
import UnitaryQFT.Shifts.Uniform

/-!
The two local diagonals in Section IV each reduce to one batch of r
product phases of width 2q. Each output word multiplies both the full
input word and the high half of its neighbor. Concatenating the two
factors saves a second call to the product phase circuit.
-/

noncomputable section
namespace UnitaryQFT.Shifts
open LinearQFT LinearQFT.Circuit Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {q r g : ℕ}

private theorem row_value (q r j : ℕ) (x y : Word (q*r)) (hj : j < r) :
    (∑ i ∈ range r, retainedTerm q r (i+j) (wordDigit q x.val i) (wordDigit q y.val j)) =
      (wordDigit q x.val (r-1-j):ℝ) * (part q y.val j).val / 2^q +
      (((neighbor q r j x).val / 2^(q/2) : ℕ):ℝ) * (part q y.val j).val /
        (2^q * 2^(q/2)) := by
  let f (i : ℕ) := (wordDigit q x.val i:ℝ) * (part q y.val j).val / 2^q
  let h (i : ℕ) := ((wordDigit q x.val i / 2^(q/2):ℕ):ℝ) * (part q y.val j).val /
    (2^q * 2^(q/2))
  have split (i : ℕ) :
      retainedTerm q r (i+j) (wordDigit q x.val i) (wordDigit q y.val j) =
        (if i = r-1-j then f i else 0) +
        (if j+1 < r then (if i = r-1-(j+1) then h i else 0) else 0) := by
    unfold retainedTerm
    split_ifs <;> first | omega | simp only [f, h, part_val, zero_add, add_zero]
  simp_rw [split]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (by omega))]
  by_cases hn : j+1 < r
  · simp only [if_pos hn, sum_ite_eq', if_pos (mem_range.mpr (show r-1-(j+1) < r by omega)),
      neighbor, part_val, f, h]
  · simp [hn, f, neighbor]

/-- The factor 2^(q/2) in the cleared low word gives exactly the
denominator of the adjacent contribution. -/
theorem row_phase (even : q/2 + q/2 = q) (x y : Word (q*r)) (j : Fin r) :
    χ (firstArg q r j.val x * secondArg q r j.val y) =
      turn (∑ i ∈ range r,
        retainedTerm q r (i+j.val) (wordDigit q x.val i) (wordDigit q y.val j.val)) := by
  have he (v : Word (2*q)) (n : ℕ) :
      χ (v * (n : Word (2*q))) = turn ((v.val:ℝ) * n / 2^(2*q)) := by
    rw [← Nat.cast_mul, ← χ_nat, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [secondArg, he, row_value q r _ x y j.isLt]
  congr 1
  rw [firstArg, castWord_val, join_apply, join_val, clearLow_val, part_val]
  push_cast
  have hp : (2:ℝ)^q = 2^(q/2) * 2^(q/2) := by rw [← pow_add, even]
  rw [two_mul, pow_add, hp]
  field_simp

private theorem turns (r : ℕ) (f : ℕ → ℝ) :
    turn (∑ i ∈ range r, f i) = ∏ i ∈ range r, turn (f i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, turn_add, ih, prod_range_succ]

theorem arguments_ideal (even : q/2 + q/2 = q) (x y : Word (q*r)) :
    Batch.ideal (arguments q r (x,y)) = turn (near q r x y) := by
  rw [Batch.ideal_product, near, wordPhase, sum_comm, turns, ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun j _ => row_phase even x y j

/-- The normalized product layer in the basis used by the batch construction. -/
def products (q r : ℕ) : Sq (Args q r) := diagonal Batch.ideal

theorem pull_products (even : q/2 + q/2 = q) :
    pull (arguments q r) (products q r) = phasePair (near q r) := by
  unfold pull phasePair products
  congr 1
  funext z
  rw [diagonal_apply_eq, arguments_ideal even]

/-- The copy and uncopy cost at most 8qr gates. Four more qr bits store the
arguments, so the common gate and workspace budget increases by 12qr. -/
theorem local_compiles {U : Sq (Args q r)} (hu : Compiles U g) :
    Compiles (pull (arguments q r) U) (g + 12 * (q*r)) := by
  simpa only [args_width, ← Nat.mul_assoc] using pull_compiles (arguments_proj q r) hu

/-- The operator error and normalization of the product layer carry over
unchanged to the retained phase. -/
theorem local_error (even : q/2 + q/2 = q) (U : Sq (Args q r)) (c : ℂ) :
    ‖pull (arguments q r) U - c • phasePair (near q r)‖ ≤ ‖U - c • products q r‖ := by
  rw [← pull_products even, ← pull_smul]
  exact pull_error _ _ _

theorem phasePair_compiles (even : q/2 + q/2 = q) (hu : Compiles (products q r) g) :
    Compiles (phasePair (near q r)) (g + 12 * (q*r)) := by
  rw [← pull_products even]
  exact local_compiles hu

end UnitaryQFT.Shifts
