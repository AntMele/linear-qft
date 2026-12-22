import HexagonV2.Plug.Layer

/-!
# Batch sizes and precision

Putting q equal to eight times the basic unit gives g+1 words in
total. We need at least one pair. Two extra bits pay for the three
approximate transforms and the polynomial remainder.
-/

noncomputable section
namespace HexagonV2.Plug
open HexagonV2.Twice HexagonV2.Checks HexagonV2.Simulation HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {q g s : ℕ} {η : ℝ}

open HexagonV2.Correction

private theorem grows {l : ℕ} (hl : 16 ≤ l) : 2048*l ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

theorem batch_bounds {l : ℕ} (hl : 16 ≤ l) :
    let q := eighth l*8
    let g := overlapCount l
    0 < q ∧ 0 < g ∧ g ≤ 2^q ∧ 2^l+2 ≤ 8*q*g := by
  let q := eighth l*8
  let g := overlapCount l
  obtain ⟨hlow,hhigh⟩ := eighth_bounds (l:=l) (by omega)
  have he : q*(g+1) = 2^l := word_divides hl
  have ha := grows hl
  have hq : 1024*l ≤ q ∧ q < 2048*l := by unfold q; omega
  have hg : 0 < g := Nat.pos_of_ne_zero (fun e => by rw [e] at he; simp at he; omega)
  refine ⟨by omega,hg,(count_le l).trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  have hh : q ≤ q*g := Nat.le_mul_of_pos_right _ hg
  rw [Nat.mul_add,Nat.mul_one] at he
  rw [Nat.mul_assoc]; change 2^l + 2 ≤ 8*(q*g)
  omega

theorem degree_bound {l : ℕ} (hl : 16 ≤ l) :
    2^l+2+1 ≤ 90*l*(order l+1) := by
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < 40*l)).mp
    (Nat.lt_succ_self (2^l/(40*l)))
  rw [mul_comm, Nat.succ_eq_add_one] at h
  have hp := grows hl
  have h' := Nat.mul_le_mul_right (order l+1) (show 2*(40*l) ≤ 90*l by omega)
  rw [Nat.mul_assoc] at h'
  unfold order at *
  omega

end HexagonV2.Plug
