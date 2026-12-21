import UnitaryQFT.Classical.Binary

/-! Read the two output streams with stack depth bounded by the address width.
The original parser is convenient for proofs but defers
every cons until after the recursive call. -/
namespace UnitaryQFT.Preprocessing.Binary

def readAux (n : ℕ) : ℕ → List Bool → List (Gate n) → Option (List (Gate n))
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | fuel+1, b :: xs, acc =>
    match read n (b :: xs) with
    | none => none
    | some (g,ys) => readAux n fuel ys (g :: acc)

theorem readAux_eq (n fuel : ℕ) (xs : List Bool) (acc : List (Gate n)) :
    readAux n fuel xs acc = (parse n fuel xs).map (acc.reverse ++ ·) := by
  induction fuel generalizing xs acc with
  | zero => cases xs <;> simp [parse,readAux]
  | succ k ih =>
    cases xs with
    | nil => simp [parse,readAux]
    | cons b xs =>
      rw [parse,readAux]
      cases he : read n (b :: xs) with
      | none => rfl
      | some v =>
        rcases v with ⟨g,ys⟩
        simp only [ih,Option.bind_eq_bind,Option.bind_some]
        cases parse n k ys <;> simp

def readStream (n : ℕ) (xs : List Bool) := readAux n xs.length xs []

theorem readStream_eq (n : ℕ) (xs : List Bool) : readStream n xs = decode n xs := by
  rw [readStream,readAux_eq,decode]
  cases parse n xs.length xs <;> simp

end UnitaryQFT.Preprocessing.Binary
