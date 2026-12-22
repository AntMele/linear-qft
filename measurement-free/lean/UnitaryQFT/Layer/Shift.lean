import UnitaryQFT.Layer.View

/-! Wire the two translations in the shift average. The input and output phases use the same two rearrangements. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Shifts

def before (s : ℕ) (B : Type) [Reg B] :
    Pos (Shift s × (B × Word s)) ≃ Pos (Space s B) where
  toFun
    | .inl (.inl j) => .inl (.inl j)
    | .inl (.inr j) => .inr (.inr j)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr j) => .inr (.inl j)
  invFun
    | .inl (.inl j) => .inl (.inl j)
    | .inr (.inr j) => .inl (.inr j)
    | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl j) => .inr (.inr j)
  left_inv := by rintro ((j|j)|(j|j)) <;> rfl
  right_inv := by rintro ((j|j)|(j|j)) <;> rfl

def after (s : ℕ) (B : Type) [Reg B] :
    Pos (Shift s × (B × Word s)) ≃ Pos (Space s B) where
  toFun
    | .inl (.inl j) => .inr (.inl j)
    | .inl (.inr j) => .inl (.inl j)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr j) => .inr (.inr j)
  invFun
    | .inr (.inl j) => .inl (.inl j)
    | .inl (.inl j) => .inl (.inr j)
    | .inl (.inr j) => .inr (.inl j)
    | .inr (.inr j) => .inr (.inr j)
  left_inv := by rintro ((j|j)|(j|j)) <;> rfl
  right_inv := by rintro ((j|j)|(j|j)) <;> rfl

def fromInput (s : ℕ) (B : Type) [Reg B] :=
  view (left (Wired.add s) (B × Word s)) (after s B)

def toOutput (s : ℕ) (B : Type) [Reg B] :=
  view (left (view (Wired.add s) (B:=Shift s) (Equiv.sumComm _ _)) (B × Word s)) (before s B)

omit [Fintype B] [DecidableEq B] in
theorem shifts_size (s : ℕ) (B : Type) [Reg B] :
    Size (fromInput s B) (78*s+1) ∧ Size (toOutput s B) (78*s+1) :=
  ⟨((add_size s).left _).view _,(((add_size s).view _).left _).view _⟩

omit [Fintype B] in
theorem shifts_has (s : ℕ) (B : Type) [Reg B] [DecidableEq B] :
    Has (fromInput s B) (inputShift s B) ∧ Has (toOutput s B) (outputShift s B) := by
  have ht := (add_has s).viewMove (Equiv.prodComm _ _) (Equiv.sumComm _ _)
    (by rintro x (i|i) <;> rfl)
  exact ⟨((add_has s).leftMove _).viewMove (outputView s B) (after s B)
      (by rintro x ((i|i)|(i|i)) <;> rfl),
    (ht.leftMove _).viewMove (inputView s B) (before s B)
      (by rintro x ((i|i)|(i|i)) <;> rfl)⟩

def prepare (s : ℕ) :=
  seq (left (Wired.mix s) (Word s)) (right (Wired.mix s) (Word s))

theorem prepare_size (s : ℕ) : Size (prepare s) (2*s) := by
  rw [two_mul]
  exact ((mix_size s).left _).seq ((mix_size s).right _)

theorem prepare_has (s : ℕ) : Has (prepare s) (Shifts.mix s) := by
  have he : plusGate s = wordHadamards s := by
    ext x y
    exact spread_entries _ _ _
  have hx := Wired.mix_has s
  rw [he] at hx
  exact (hx.left _).seq (hx.right _)

end Layer

end UnitaryQFT.Preprocessing.Wired
