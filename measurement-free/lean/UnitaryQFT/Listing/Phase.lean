import UnitaryQFT.Listing.Action

/-! A diagonal three-qubit phase as a sum of seven parity phases.
All indexed gates are over H, T and CNOT. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
namespace Control
variable {n : ℕ} {a b c : Fin n} {l : List (Gate n)}


def powT (a : Fin n) (k : ℕ) : List (Gate n) := List.replicate k (.T a)

def code (k : ℕ) (u : Bool) : Word 3 := if u then k else 0

theorem power (a : Fin n) (k : ℕ) (l : List (Gate n)) (x y : State n) :
    run (powT a k ++ l) x y = run l x y * χ (code k (y a)) := by
  induction k with
  | zero => simp [powT,code]
  | succ k ih =>
    rw [powT,List.replicate_succ,List.cons_append,run,Gate.matrix,Matrix.mul_diagonal]
    rw [powT] at ih
    rw [ih]
    cases y a <;> simp [code,χ_add,mul_assoc]

def xorT (a b : Fin n) (h : a ≠ b) :=
  [Gate.CNOT a b h] ++ powT b 7 ++ [.CNOT a b h]

theorem xor_run (h : a ≠ b) (l : List (Gate n)) (x y : State n) :
    run (xorT a b h ++ l) x y = run l x y * χ (code 7 (y b ^^ y a)) := by
  simp only [xorT,List.append_assoc,List.cons_append,List.nil_append,Seed.cnot_step,power,
    Function.update_self,Function.update_of_ne h,Function.update_idem]
  simp

def tripleT (a b c : Fin n) (i : a ≠ c) (j : b ≠ c) :=
  [Gate.CNOT a c i, .CNOT b c j] ++ powT c 1 ++ [.CNOT b c j,.CNOT a c i]

theorem triple_run (i : a ≠ c) (j : b ≠ c) (l : List (Gate n)) (x y : State n) :
    run (tripleT a b c i j ++ l) x y = run l x y * χ (code 1 ((y c ^^ y a) ^^ y b)) := by
  simp only [tripleT,List.append_assoc,List.cons_append,List.nil_append,Seed.cnot_step,
    power,Function.update_self,Function.update_of_ne i,Function.update_of_ne j,
    Function.update_idem]
  simp

def ccz (a b c : Fin n) (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) : List (Gate n) :=
  powT a 1 ++ powT b 1 ++ powT c 1 ++ xorT a b h ++ xorT a c i ++
  xorT b c j ++ tripleT a b c i j

theorem parity (u v w : Bool) :
    code 1 ((w ^^ u) ^^ v) + code 7 (w ^^ v) + code 7 (w ^^ u) +
    code 7 (v ^^ u) + code 1 w + code 1 v + code 1 u = code 4 (u && v && w) := by
  cases u <;> cases v <;> cases w <;> decide

theorem minus : χ (4 : Word 3) = -1 := by
  have he := χ_nat 3 4
  norm_num [turn] at he
  rw [he,show 2 * Real.pi * (1/2:ℝ) = Real.pi by ring, LinearQFT.phase, Complex.exp_pi_mul_I]

theorem ccz_run (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (l : List (Gate n)) (x y : State n) :
    run (ccz a b c h i j ++ l) x y =
      if y a && y b && y c then -run l x y else run l x y := by
  simp only [ccz,List.append_assoc,power,xor_run,triple_run]
  have he (z : ℂ) (u v : Word 3) : z * χ u * χ v = z * χ (u+v) := by rw [χ_add,mul_assoc]
  simp only [he,parity]
  cases y a && y b && y c <;> simp [code,minus]

end Control
end UnitaryQFT.Preprocessing.Listing
