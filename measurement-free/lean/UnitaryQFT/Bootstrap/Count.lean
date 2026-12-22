import UnitaryQFT.Bootstrap.Trial

/-! Bounds for the search on a short block. The number of enumerated lists is bounded at every gate and scratch budget. -/
namespace UnitaryQFT.Preprocessing.Bootstrap
open LinearQFT LinearQFT.Circuit Listing Calibration Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Search
variable {s w C n b : ℕ}

theorem alphabet_bound (n : ℕ) : (alphabet n).length+1 ≤ (n+1)^2 := by
  have one (i : Fin n) : (Search.row i).length ≤ n+2 := by
    have hh (xs : List (Fin n)) :
        (xs.flatMap fun j => if h : i ≠ j then [Gate.CNOT i j h] else []).length ≤ xs.length := by
      induction xs with
      | nil => simp
      | cons j ys ih =>
        rw [List.flatMap_cons,List.length_append,List.length_cons]
        split <;> simp only [List.length_cons,List.length_nil] <;> omega
    simpa only [Search.row,List.length_cons,List.length_finRange,Nat.succ_le_succ_iff] using
      Nat.succ_le_succ (Nat.succ_le_succ (hh (List.finRange n)))
  have many (xs : List (Fin n)) : (xs.flatMap Search.row).length ≤ xs.length*(n+2) := by
    induction xs with
    | nil => simp
    | cons i ys ih =>
      rw [List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (one i)
  unfold alphabet
  have := many (List.finRange n)
  rw [List.length_finRange] at this
  exact (Nat.add_le_add_right this _).trans_eq (by ring)

theorem rows_le (hn : n+1 ≤ b) (g : ℕ) :
    (enumerate n g).length ≤ 2^((2*b)*g) := by
  have ha : (alphabet n).length+1 ≤ 2^(2*b) := by
    rw [pow_mul']
    exact (alphabet_bound n).trans (Nat.pow_le_pow_left (hn.trans Nat.lt_two_pow_self.le) _)
  induction g with
  | zero => simp [enumerate]
  | succ g ih =>
    rw [enumeration_size,Nat.mul_succ,pow_add,mul_comm (2^_)]
    have hh := Nat.mul_le_mul ha ih
    rw [Nat.succ_mul] at hh
    have he : 1 ≤ (enumerate n g).length := List.length_pos_of_mem
      ((mem_enumerate (g:=g) ([] : List (Gate n))).mpr (by simp))
    exact (Nat.add_le_add_left he _).trans hh

def widthBound (C s : ℕ) := (C+300)*s

theorem single (gs : List (Gate (s+w))) (hs : 1 ≤ s) (hw : w ≤ C*s)
    (hg : gs.length ≤ C*s) : (probe s w gs).cost ≤ 2^(32*widthBound C s) := by
  let B := widthBound C s
  have hb : B = C*s+300*s := by unfold B widthBound;ring
  have hw' : s+w ≤ (C+1)*s := by rw [add_mul];omega
  have hg' := hg.trans (Nat.mul_le_mul_right s (Nat.le_succ C))
  have h₀ : Seed.tabulationCost s gs ≤ 2^(31*B) := by
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ s+w by omega)
    apply ((Nat.mul_le_mul_right (Seed.work gs) (Nat.mul_le_mul ht ht)).trans
      (Seed.table_exp gs hs hw' hg')).trans
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul,mul_assoc,add_mul]
    omega
  have h₁ : 16384*(2^s)^3*(cell s gs.length)^4 ≤ 2^(31*B) := by
    have hc : cell s gs.length ≤ 2^B :=
      le_trans (by have := (cell_bounds s gs.length).2.2;omega : cell s gs.length ≤ B)
        Nat.lt_two_pow_self.le
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)).trans
    rw [show (16384:ℕ) = 2^14 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (probe_cost gs).trans
  apply (Nat.add_le_add h₀ h₁).trans
  rw [←mul_two,←pow_succ]
  change 2^(31*B+1) ≤ 2^(32*B)
  exact Nat.pow_le_pow_right (by decide) (by omega)

end UnitaryQFT.Preprocessing.Bootstrap
