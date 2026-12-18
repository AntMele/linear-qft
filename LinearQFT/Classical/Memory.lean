import LinearQFT.RAM.Commands
import LinearQFT.Decoder.Family

/-!
Layout of the decoder. A mask uses one bit per position. A label uses
one cell per bit, with the bit position as the first coordinate. A stack
occupies the last entries of a row and grows downwards. Neither visits
nor flips needs a counter in memory.
-/

namespace LinearQFT.DecodeRAM
open Decoder RAM Finset
open scoped symmDiff

inductive Bank
  | col | row | rowLen | adjacent | adjLen
  | guess | unsat | stack | depth
  | last | carry | labels | syndrome
  | left | right | secondLeft | secondRight | borrow | firstAnswer
  | source | sourceRows
deriving DecidableEq, Fintype, Repr

inductive Var
  | head | tail | votes | pass | edge | slot | sumIx | pivot
  | msg | check | layer | shift | parity | bitPos | tmp | value | copy
deriving DecidableEq, Fintype, Repr

inductive Dim
  | m | h | p | d | D | neighborhood | fuel | four
deriving DecidableEq, Fintype, Repr

abbrev Mem := Store Bank
abbrev Env := Loc Var
abbrev Val := Expr Bank Var Dim
abbrev Code := Cmd Bank Var Dim

def limit (m h p d D : ℕ) := budget m h d D + m + h + p + 2*d + 2*D + d*D + 8

def size (m h p d D : ℕ) : Dim → ℕ
  | .m => m
  | .h => h
  | .p => p
  | .d => d
  | .D => D
  | .neighborhood => d*D
  | .fuel => budget m h d D
  | .four => 4

def shape (m h p d D : ℕ) : Shape Dim where
  cap := limit m h p d D
  extent := size m h p d D
  fit k := by cases k <;> simp only [size, limit] <;> omega

variable {m h p d D : ℕ} {a : Mem} {G : Graph m h}

def HasMask (x : ℕ → ℕ) (u : Mask m) : Prop :=
  ∀ i : Fin m, x i = if i ∈ u then 1 else 0

def HasList (x : ℕ → ℕ) (l : List (Fin m)) (base := 0) : Prop :=
  ∀ i (hi : i < l.length), x (base + i) = l[i].val

def HasSet (x : ℕ → ℕ) (u : Mask m) : Prop :=
  ∀ i : Fin u.card, x i = (u.orderEmbOfFin rfl i).val

theorem hasSet_iff (x : ℕ → ℕ) (u : Mask m) :
    HasSet x u ↔ HasList x (u.sort (· ≤ ·)) := by
  constructor
  · intro hx i hi
    have e := hx ⟨i, by simpa using hi⟩
    rw [orderEmbOfFin_apply] at e
    simpa using e
  · intro hx i
    rw [orderEmbOfFin_apply]
    simpa using hx i (by simp)

structure Tables (G : Graph m h) (a : Mem) : Prop where
  col : ∀ i : Fin m, HasSet (a .col i) (G.col i)
  row : ∀ j : Fin h, HasSet (a .row j) (G.row j)
  rowLen : ∀ j : Fin h, a .rowLen 0 j = (G.row j).card
  adjacent : ∀ i : Fin m, HasSet (a .adjacent i) (G.affected i)
  adjLen : ∀ i : Fin m, a .adjLen 0 i = (G.affected i).card

structure Matches (s : Shape Dim) (a : Mem) (c : Cursor m h) : Prop where
  guess : HasMask (a .guess 0) c.guess
  unsat : HasMask (a .unsat 0) c.unsat
  depth : a .depth 0 0 = c.stack.length
  fits : c.stack.length ≤ s.cap
  stack : HasList (a .stack 0) c.stack (s.cap - c.stack.length)

/-- Frame condition for the four scratch arrays used by the binary decoder. -/
def Preserves (a b : Mem) : Prop :=
  ∀ k, k ≠ .guess → k ≠ .unsat → k ≠ .stack → k ≠ .depth → b k = a k

theorem Preserves.refl (a : Mem) : Preserves a a := fun _ _ _ _ _ => rfl

theorem Preserves.trans {a b c : Mem} (x : Preserves a b) (y : Preserves b c) :
    Preserves a c := fun k h₁ h₂ h₃ h₄ => (y k h₁ h₂ h₃ h₄).trans (x _ h₁ h₂ h₃ h₄)

theorem Preserves.tables {b : Mem} (x : Preserves a b) (ht : Tables G a) :
    Tables G b := by
  have he (k : Bank) (h : k ≠ .guess ∧ k ≠ .unsat ∧ k ≠ .stack ∧ k ≠ .depth) :
      b k = a k := x _ h.1 h.2.1 h.2.2.1 h.2.2.2
  constructor
  · rw [he .col (by decide)]; exact ht.col
  · rw [he .row (by decide)]; exact ht.row
  · rw [he .rowLen (by decide)]; exact ht.rowLen
  · rw [he .adjacent (by decide)]; exact ht.adjacent
  · rw [he .adjLen (by decide)]; exact ht.adjLen

@[simp] theorem cap_eq : (shape m h p d D).cap = limit m h p d D := rfl
@[simp] theorem size_eq (k : Dim) : (shape m h p d D).extent k = size m h p d D k := rfl

theorem small (x : ℕ) (hx : x ≤ max m h) : x ≤ limit m h p d D := by
  unfold limit
  omega

end LinearQFT.DecodeRAM
