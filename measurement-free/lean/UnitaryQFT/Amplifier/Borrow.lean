import UnitaryQFT.Listing.Toffoli

/-! A reversible comparison. Each bit writes one borrow into a fresh wire. The input digit and the previous borrow are restored immediately. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

variable {n : ℕ} {a b c : Fin n}

def notGate (i : Fin n) : List (Gate n) := [.H i] ++ powT i 4 ++ [.H i]

theorem notRun (i : Fin n) (l : List (Gate n)) (x y : State n) :
    run (notGate i ++ l) x y = run l x (Function.update y i (!y i)) := by
  simp only [notGate,List.append_assoc,List.cons_append,List.nil_append,Seed.had_step,power,
    Function.update_self,Function.update_idem]
  cases y i <;> simp [code,minus] <;> ring_nf <;> rw [Control.half] <;> ring

def borrow (t x u : Bool) : Bool := if t then u || !x else u && !x

def step (a b c : Fin n) (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (t : Bool) :=
  if t then notGate c ++ notGate b ++ toff a b c h i j ++ notGate b
  else notGate a ++ toff a b c h i j ++ notGate a

theorem stepSize (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (t : Bool) :
    (step a b c h i j t).length ≤ 55 := by
  cases t <;> simp [step,toff_size,notGate,powT]

theorem stepRun (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (t : Bool)
    (l : List (Gate n)) (x y : State n) :
    run (step a b c h i j t ++ l) x y =
      run l x (Function.update y c (y c ^^ borrow t (y a) (y b))) := by
  have ha (u v : Bool) :
      Function.update (Function.update (Function.update y a u) c v) a (y a) =
        Function.update y c v := by
    rw [Function.update_comm i.symm,Function.update_idem,Function.update_eq_self]
  cases t
  · simp [step,List.append_assoc,notRun,toff_run,h.symm,i.symm,i,ha,borrow,Bool.and_comm]
  · simp only [step,if_true,List.append_assoc,notRun,toff_run,Function.update_self,
      Function.update_of_ne h,Function.update_of_ne j,Function.update_of_ne j.symm,
      Function.update_of_ne i,Bool.not_not]
    rw [Function.update_comm j,Function.update_idem]
    rw [Function.update_idem,Function.update_comm j.symm,Function.update_eq_self]
    cases y a <;> cases y b <;> cases y c <;> rfl

end UnitaryQFT.Preprocessing.Amplifier
