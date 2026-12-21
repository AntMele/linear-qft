import UnitaryQFT.Circuit.Alphabet

/-! Indexed instructions on a fixed set of wires. Lists are in time order.
The first wire of CNOT is its control and the second is its target. -/
namespace UnitaryQFT.Preprocessing

inductive Gate (n : ℕ) where
  | H (i : Fin n)
  | T (i : Fin n)
  | CNOT (i j : Fin n) (h : i ≠ j)
  deriving DecidableEq

noncomputable section
open LinearQFT LinearQFT.Circuit Matrix

variable {n : ℕ}

def Gate.matrix : Gate n → Sq (Fin n → Bool)
  | .H i => Matrix.of fun x y =>
      if x = Function.update y i (x i) then hadamard (x i) (y i) else 0
  | .T i => Matrix.diagonal fun x => if x i then χ (1 : Word 3) else 1
  | .CNOT i j _ => Matrix.of fun x y =>
      if x = Function.update y j (y j ^^ y i) then 1 else 0

def run : List (Gate n) → Sq (Fin n → Bool)
  | [] => 1
  | g::gs => run gs * g.matrix

theorem run_append (l l' : List (Gate n)) : run (l ++ l') = run l' * run l := by
  induction l with
  | nil => simp [run]
  | cons g gs ih => simp only [List.cons_append,run,ih,Matrix.mul_assoc]

theorem run_single (g : Gate n) : run [g] = g.matrix := by
  simp [run]

end
end UnitaryQFT.Preprocessing
