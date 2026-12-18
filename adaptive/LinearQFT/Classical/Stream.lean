import LinearQFT.Classical.Worklist

/-!
The vertical direction of the label array is the bit position. One pass
uses the previous bits to find a sparse transition layer, reconstructs the
current bits, writes that row and updates the carry registers.
-/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd
open scoped symmDiff

def hits : Val :=
  .total .edge .D
    (.select (.load .rowLen 0 (.reg .check) - .reg .edge)
      (.load .last 0 (.load .row (.reg .check) (.reg .edge))) 0)

def exclusive (x y : Val) : Val := .low (x + y)

def needed : Val :=
  exclusive (.load .syndrome (.reg .layer) (.reg .check))
    (exclusive (.low (.load .carry 0 (.reg .check))) (.low hits))

def nextBit : Val := exclusive (.load .guess 0 (.reg .msg)) (.load .last 0 (.reg .msg))

def updateCarry : Val := .half (.load .carry 0 (.reg .check) + hits)

def initStream : Code := tab .last 0 .msg .m 0 ▷ tab .carry 0 .check .h 0

def newSyndrome : Code := tab .unsat 0 .check .h needed

def writeBits : Code :=
  tab .last 0 .msg .m nextBit ▷
  tab .labels (.reg .layer) .msg .m (.load .last 0 (.reg .msg))

def advance : Code := newSyndrome ▷ binary ▷ writeBits ▷ tab .carry 0 .check .h updateCarry

def stream : Code := initStream ▷ loop .layer .p advance

variable {m h p d D : ℕ} {a : Mem} {G : Graph m h} {l : Env}

/-- A word array in column order. -/
def Words {n : ℕ} (x : Cell) (v : Fin n → Word p) : Prop :=
  ∀ k, k < p → ∀ i : Fin n, x k i = digit (v i).val k

structure AtLayer (a : Mem) (k : ℕ) (r : Registers m h) : Prop where
  last : HasMask (a .last 0) r.last
  carry : ∀ j : Fin h, a .carry 0 j = r.carry j
  written : ∀ t, t < k → ∀ i : Fin m, a .labels t i = digit (r.written i) t

/-- Only the binary and streaming scratch arrays can change in a pass. -/
def Keeps (a b : Mem) : Prop := ∀ k, k ≠ .guess → k ≠ .unsat → k ≠ .stack →
    k ≠ .depth → k ≠ .last → k ≠ .carry → k ≠ .labels → b k = a k

theorem Keeps.trans {a b c : Mem} (x : Keeps a b) (y : Keeps b c) :
    Keeps a c := fun k h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
  (y k h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans (x _ h₁ h₂ h₃ h₄ h₅ h₆ h₇)

theorem Keeps.tables {b : Mem} (x : Keeps a b) (ht : Tables G a) : Tables G b := by
  constructor
  · rw [x .col] <;> first | exact ht.col | decide
  · rw [x .row] <;> first | exact ht.row | decide
  · rw [x .rowLen] <;> first | exact ht.rowLen | decide
  · rw [x .adjacent] <;> first | exact ht.adjacent | decide
  · rw [x .adjLen] <;> first | exact ht.adjLen | decide

theorem hits_spec (ht : Tables G a) (hb : G.Bounded D)
    {u : Mask m} (hu : HasMask (a .last 0) u) {j : Fin h} (hj : l .check = j) :
    hits.eval (shape m h p d D) a l = (u ∩ G.row j).card := by
  have hw : 1 ≤ limit m h p d D := by unfold limit; omega
  have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans (le_max_right _ _))
  have hd : D ≤ limit m h p d D := by unfold limit; omega
  have hrow := hb j
  have hcnt := (card_le_card (inter_subset_right (s₁ := u) (s₂ := G.row j))).trans
    (hrow.trans hd)
  simp only [hits, eval, size_eq, size, cap_eq, Nat.zero_min,
    Function.update_self, Function.update_of_ne (show Var.check ≠ Var.edge by decide), hj,
    min_eq_left hh, ht.rowLen, min_eq_left (hrow.trans hd)]
  rw [← min_eq_left hcnt]
  congr 1
  apply count_padded u (G.row j) _ hrow
  · intro i
    have hi := i.isLt
    have he := ((G.row j).orderEmbOfFin rfl i).isLt
    rw [min_eq_left (hi.le.trans (hrow.trans hd)), if_neg (by omega), ht.row _ i,
      min_eq_left (small _ (he.le.trans (le_max_left _ _)))]
    exact loadMask hu _ hw
  · intro k hk hk'
    rw [min_eq_left (hk'.le.trans hd), if_pos (by omega)]

end LinearQFT.DecodeRAM
