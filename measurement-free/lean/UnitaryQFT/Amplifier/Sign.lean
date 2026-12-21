import UnitaryQFT.Amplifier.Scan

/-! Apply a sign on the final comparison bit, then run the comparison backwards. Both signs of the zero reflection are needed for controlled use. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

variable {m t n : ℕ}

def sign (invert u : Bool) : ℂ := if invert ^^ u then -1 else 1

def applyFlag (i : Fin n) (invert : Bool) :=
  if invert then notGate i ++ powT i 4 ++ notGate i else powT i 4

theorem flagRun (i : Fin n) (invert : Bool) (l : List (Gate n)) (x y : State n) :
    run (applyFlag i invert ++ l) x y = run l x y * sign invert (y i) := by
  cases invert <;>
    simp [applyFlag,List.append_assoc,notRun,power,Function.update_idem] <;>
    cases y i <;> simp [sign,code,minus]

def compareSign (m : ℕ) (b invert : Bool) (digits : ℕ → Bool) :=
  let gs := sweep m b digits m
  gs ++ applyFlag (flag m m le_rfl) invert ++ Binary.backwards gs

theorem compareSize (m : ℕ) (b invert : Bool) (digits : ℕ → Bool) :
    (compareSign m b invert digits).length ≤ 440*m+64 := by
  have hc : (applyFlag (flag m m le_rfl) invert).length ≤ 16 := by
    cases invert <;> simp [applyFlag,notGate,powT]
  simp only [compareSign,List.length_append]
  have := Binary.backwards_size (sweep m b digits m)
  have := sweepSize (m:=m) m b digits
  omega

theorem compareRun (b invert : Bool) (digits : ℕ → Bool)
    (ht : t < 2^m) (hd : ∀ i < m, digits i = t.testBit i)
    (x : State (space m)) (y : Word m) :
    run (compareSign m b invert digits) x (line (m+1) y) =
      (1 : Sq (State (space m))) x (line (m+1) y) * sign invert (initial b y.val t) := by
  let gs := sweep m b digits m
  have he : run (gs ++ Binary.backwards gs) = 1 := by
    rw [run_append,Binary.backwards_correct,(run_iso gs).gram]
  have hf : saved y b t m (flag m m le_rfl) = initial b y.val t := by
    simp [saved,flag,testLast _ _ ht]
  unfold compareSign
  dsimp only
  rw [List.append_assoc,swept le_rfl y b digits hd,flagRun,hf,←he]
  unfold gs
  rw [swept le_rfl y b digits hd]

theorem compareMatrix (b invert : Bool) (digits : ℕ → Bool)
    (ht : t < 2^m) (hd : ∀ i < m, digits i = t.testBit i) :
    run (compareSign m b invert digits) * move (line (n:=m) (m+1)) =
      move (line (n:=m) (m+1)) * diagonal (fun y : Word m => sign invert (initial b y.val t)) := by
  ext i y
  rw [move_col, Matrix.mul_diagonal,compareRun _ _ _ ht hd]
  simp [Matrix.one_apply,move]

end UnitaryQFT.Preprocessing.Amplifier
