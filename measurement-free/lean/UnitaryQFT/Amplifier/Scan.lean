import UnitaryQFT.Amplifier.Digits
import UnitaryQFT.Listing.Wires

/-! A sweep over an m-bit word. At stage k only the first k+1 flags may be occupied. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

abbrev space (m : ℕ) := m + (m+1)

def flag (m i : ℕ) (hi : i ≤ m) : Fin (space m) := ⟨m+i, by unfold space; omega⟩
def data (m i : ℕ) (hi : i < m) : Fin (space m) := ⟨i, by unfold space; omega⟩

def staged (m : ℕ) (digits : ℕ → Bool) (i : ℕ) : List (Gate (space m)) :=
  if hi : i < m then
    step (data m i hi) (flag m i hi.le) (flag m (i+1) hi)
      (by simp [data,flag];omega) (by simp [data,flag];omega) (by simp [flag]) (digits i)
  else []

def sweep (m : ℕ) (b : Bool) (digits : ℕ → Bool) (k : ℕ) : List (Gate (space m)) :=
  (if b then notGate (flag m 0 (Nat.zero_le _)) else []) ++
    (List.range k).flatMap (staged m digits)

variable {m t : ℕ}

def saved (y : Word m) (b : Bool) (t k : ℕ) (i : Fin (space m)) : Bool :=
  if i.val < m then bit y i.val else
  if i.val ≤ m+k then test b y.val t (i.val-m) else false

theorem start (y : Word m) (b : Bool) (t : ℕ) :
    (if b then Function.update (line (m+1) y) (flag m 0 (Nat.zero_le _)) true
     else line (m+1) y) = saved y b t 0 := by
  funext i
  by_cases e : i = flag m 0 (Nat.zero_le _)
  · subst i
    cases b <;> simp [saved,line,flag]
  · have hn : i.val ≠ m := fun h => e (Fin.ext h)
    have h : (if b then Function.update (line (m+1) y) (flag m 0 (Nat.zero_le _)) true
        else line (m+1) y) i = line (m+1) y i := by
      split
      · exact Function.update_of_ne e _ _
      · rfl
    rw [h]
    unfold saved line
    split_ifs <;> first | rfl | omega

theorem advance {i : ℕ} (hi : i < m) (y : Word m) (b : Bool) (t : ℕ) :
    Function.update (saved y b t i) (flag m (i+1) hi) (test b y.val t (i+1)) =
      saved y b t (i+1) := by
  funext j
  by_cases he : j = flag m (i+1) hi
  · rw [he,Function.update_self]
    simp [saved,flag]
  · rw [Function.update_of_ne he]
    have hn : j.val ≠ m+(i+1) := fun h => he (Fin.ext h)
    simp only [saved,show (j.val ≤ m+(i+1)) = (j.val ≤ m+i) by apply propext; omega]

theorem next {i : ℕ} (hi : i < m) (y : Word m) (b : Bool) (digits : ℕ → Bool)
    (ht : digits i = t.testBit i) (x : State (space m)) (l : List (Gate (space m))) :
    run (staged m digits i ++ l) x (saved y b t i) =
      run l x (saved y b t (i+1)) := by
  rw [staged,dif_pos hi,stepRun,ht,←advance hi,testStep]
  have h₀ : saved y b t i (flag m (i+1) hi) = false := by simp [saved,flag]
  have h₁ : saved y b t i (data m i hi) = y.val.testBit i := by simp [saved,data,hi,bit]
  have h₂ : saved y b t i (flag m i hi.le) = test b y.val t i := by simp [saved,flag]
  rw [h₀,h₁,h₂,Bool.false_xor]

theorem swept {k : ℕ} (hk : k ≤ m) (y : Word m) (b : Bool) (digits : ℕ → Bool)
    (ht : ∀ i < m, digits i = t.testBit i) (x : State (space m)) (l : List (Gate (space m))) :
    run (sweep m b digits k ++ l) x (line (m+1) y) = run l x (saved y b t k) := by
  induction k generalizing l with
  | zero =>
    rw [← start]
    cases b <;> simp [sweep,notRun,flag,line]
  | succ k ih =>
    have h : sweep m b digits (k+1) = sweep m b digits k ++ staged m digits k := by
      simp [sweep,List.range_succ,List.append_assoc]
    rw [h,List.append_assoc,ih (by omega),next hk _ _ _ (ht k hk)]

theorem sweepSize (k : ℕ) (b : Bool) (digits : ℕ → Bool) :
    (sweep m b digits k).length ≤ 6 + 55*k := by
  rw [sweep,List.length_append]
  apply Nat.add_le_add
  · cases b <;> simp [notGate,powT]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
        List.length_append, Nat.mul_succ]
      apply Nat.add_le_add ih
      unfold staged
      split
      · apply stepSize
      · simp

end UnitaryQFT.Preprocessing.Amplifier
