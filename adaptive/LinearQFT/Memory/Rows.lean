import LinearQFT.Classical.Execute

/-!
A finite representation of the mutable memory during a single bit pass.
Every address is relative to the same fixed read-only store. We allow two
word ranges for a fill whose starting position can be as large as the cap.
-/

namespace LinearQFT.Compact
open RAM RAM.Cmd DecodeRAM

def Single.index : Val → Bool
  | .lit 0 | .reg .layer => true
  | _ => false

/-- All assignments target the first row when the layer register is zero. -/
def single : Code → Bool
  | .idle => true
  | .put _ i _ _ | .fill _ i _ _ _ _ _ => Single.index i
  | .seq x y | .branch _ x y => single x && single y
  | .localReg v _ x | .loop v _ x => decide (v ≠ .layer) && single x

theorem single_pass : single advance = true := by decide

variable {s : Shape Dim} {base a : Mem} {l : Env} {x : Val}

theorem first_row (i : Single.index x = true) (hl : l .layer = 0) :
    x.eval s a l = 0 := by
  cases x <;> try contradiction
  · rename_i n; cases n <;> simp_all [Single.index,Expr.eval]
  · rename_i v; cases v <;> simp_all [Single.index,Expr.eval]

abbrev Rows (s : Shape Dim) := Bank → Fin (2*s.cap+1) → Fin (s.cap+1)

def Fits (base : Mem) (s : Shape Dim) (a : Mem) : Prop :=
  (∀ b i j, i ≠ 0 ∨ 2*s.cap < j → a b i j = base b i j) ∧
  ∀ b j, j ≤ 2*s.cap → a b 0 j ≤ s.cap

def pack (s : Shape Dim) (a : Mem) : Rows s :=
  fun b j => ⟨min (a b 0 j) s.cap, Nat.lt_succ_of_le (min_le_right _ _)⟩

def expand (base : Mem) (s : Shape Dim) (t : Rows s) : Mem := fun b i j =>
  if h : i = 0 ∧ j < 2*s.cap+1 then t b ⟨j,h.2⟩ else base b i j

theorem roundtrip (ha : Fits base s a) : expand base s (pack s a) = a := by
  funext b i j
  unfold expand
  split
  · rename_i h
    obtain ⟨rfl,hj⟩ := h
    exact min_eq_left (ha.2 b j (by omega))
  · exact (ha.1 b i j (by omega)).symm

theorem replace_row (ha : Fits base s a) (b : Bank) (r : ℕ → ℕ)
    (hu : ∀ j, 2*s.cap < j → r j = a b 0 j)
    (hb : ∀ j, j ≤ 2*s.cap → r j ≤ s.cap) :
    Fits base s (write a b 0 r) := by
  constructor
  · intro c i j h
    by_cases hc : c = b
    · subst c
      by_cases hi : i = 0
      · subst i
        rw [write_here,hu _ (by omega),ha.1 _ _ _ h]
      · rw [write_row _ _ _ hi,ha.1 _ _ _ h]
    · rw [write_other _ _ _ hc,ha.1 _ _ _ h]
  · intro c j h
    by_cases hc : c = b
    · subst c; rw [write_here]; exact hb j h
    · rw [write_other _ _ _ hc]; exact ha.2 c j h

theorem put_fits (ha : Fits base s a) (hl : l .layer = 0) (b : Bank)
    (i j x : Val) (hi : Single.index i = true) :
    Fits base s (exec s l a (.put b i j x)) := by
  rw [exec]
  rw [first_row hi hl]
  refine replace_row ha _ _ ?_ ?_
  · intro k hk
    have := Expr.bounded s a l j
    rw [Function.update_of_ne (by omega : k ≠ j.eval s a l)]
  · intro k hk
    rw [Function.update_apply]
    split
    · exact Expr.bounded _ _ _ _
    · exact ha.2 _ _ hk

theorem fill_fits (ha : Fits base s a) (hl : l .layer = 0) (b : Bank)
    (i j n : Val) (v : Var) (k : Dim) (x : Val) (hi : Single.index i = true) :
    Fits base s (exec s l a (.fill b i j n v k x)) := by
  rw [exec]
  rw [first_row hi hl]
  refine replace_row ha _ _ ?_ ?_
  · intro t ht
    have := Expr.bounded s a l j
    have := s.fit k
    unfold patch
    rw [if_neg (by omega)]
  · intro t ht
    unfold patch
    split
    · exact Expr.bounded _ _ _ _
    · exact ha.2 _ _ ht

end LinearQFT.Compact
