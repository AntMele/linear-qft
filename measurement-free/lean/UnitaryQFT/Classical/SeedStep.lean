import UnitaryQFT.Classical.Gate

/-! Entrywise recurrences for a list of elementary gates. For a fixed
input column the Hadamard has two possible successors. The phase gate
and controlled NOT each have one. -/
namespace UnitaryQFT.Preprocessing.Seed
open LinearQFT Matrix Finset
open scoped Real
variable {n : ℕ}

theorem had_column (i : Fin n) (x y : Fin n → Bool) :
    (Gate.H i).matrix x y =
      (if x = Function.update y i false then sc 1 else 0) +
      (if x = Function.update y i true then (if y i then -sc 1 else sc 1) else 0) := by
  have he (b : Bool) (hb : x i ≠ b) : x ≠ Function.update y i b := by
    intro h
    apply hb
    rw [h, Function.update_self]
  cases h : x i with
  | false => simp [Gate.matrix,hadamard,h,he true (by simp [h])]
  | true => simp [Gate.matrix,hadamard,h,he false (by simp [h])]

theorem had_step (gs : List (Gate n)) (i : Fin n) (x y : Fin n → Bool) :
    run (.H i::gs) x y =
      (run gs x (Function.update y i false) +
        (if y i then -run gs x (Function.update y i true)
                else run gs x (Function.update y i true))) * sc 1 := by
  simp only [run, Matrix.mul_apply, had_column, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases y i <;> simp [add_mul]

theorem phase_step (gs : List (Gate n)) (i : Fin n) (x y : Fin n → Bool) :
    run (.T i::gs) x y = if y i then run gs x y * Complex.exp (π*Complex.I/4)
      else run gs x y := by
  have he : χ (1 : Word 3) = Complex.exp (π*Complex.I/4) := by
    rw [χ_turn,turn,phase]
    rw [show (1 : Word 3).val = 1 by decide]
    push_cast
    ring_nf
  rw [run, Gate.matrix, Matrix.mul_diagonal, he]
  cases y i <;> simp

theorem cnot_step (gs : List (Gate n)) (i j : Fin n) (h : i ≠ j) (x y : Fin n → Bool) :
    run (.CNOT i j h::gs) x y = run gs x (Function.update y j (y j ^^ y i)) := by
  simp [run, Gate.matrix, Matrix.mul_apply]

end UnitaryQFT.Preprocessing.Seed
