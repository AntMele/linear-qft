import LinearQFT.Workspace.Support

/-!
Physical bit capacities for the control stack and for a complete reply,
even in scans where the measurement output will immediately be discarded.
-/

namespace LinearQFT.Control
open Compact Resource Factory

abbrev Stack (w k : ℕ) := Fin k → Fin (columns w) → Fin (2^(k*(w+1)))
def stackBits (w k : ℕ) := k*(columns w*(k*(w+1)))

def readStack {w k : ℕ} (a : Stack w k) (i j : ℕ) : ℕ :=
  if h : i < k ∧ j < columns w then a ⟨i,h.1⟩ ⟨j,h.2⟩ else 0

theorem finite_stack {w k : ℕ} {s : State} (h : Resident w k s) :
    ∃ a : Stack w k, readStack a = s.rows := by
  let a : Stack w k := fun i j =>
    ⟨s.rows i j, (bits_fit _).trans_le
      (Nat.pow_le_pow_right (by decide) (h.width ▸ h.fit i j))⟩
  refine ⟨a,?_⟩
  funext i j
  rw [readStack]
  split
  · rfl
  · exact (h.support i j (by omega)).symm

theorem allocated (w k : ℕ) : Stores (Stack w k) (stackBits w k) := by
  have he : Stores (Fin (2^(k*(w+1)))) (k*(w+1)) := by simp [Stores]
  exact (he.row _).row _

theorem word_space (p : ℕ) : Stores (Word p) p := by simp [Stores,Word]

theorem pair_space (p : ℕ) : Stores (Pair p) (p+p) :=
  (word_space p).product (word_space p)

theorem wire_space (p m : ℕ) : Stores (Wires p m) (m*(p+p)) :=
  (pair_space p).row m

theorem stores_more {A : Type} [Fintype A] {a b : ℕ} (h : Stores A a) (he : a ≤ b) :
    Stores A b := Nat.le_trans h (Nat.pow_le_pow_right (by decide) he)

theorem reply_space (s : State) (q : Query) :
    Stores (q.eval s).Reply (4*(s.width+1)^2) := by
  have h (x y : ℕ) : min y s.width * (min x s.width + min x s.width) ≤ 2*(s.width+1)^2 := by
    refine (Nat.mul_le_mul (min_le_right y s.width)
      (Nat.add_le_add (min_le_right x s.width) (min_le_right _ _))).trans ?_
    nlinarith
  cases q with
  | toss p m | check _ p m | discard _ p m =>
    change Stores (Wires (min (p.eval s) s.width) (min (m.eval s) s.width)) _
    exact stores_more (wire_space _ _) ((h _ _).trans (by omega))
  | release _ _ p m =>
    change Stores (Checks (min (p.eval s) s.width) (min (m.eval s) s.width)) _
    have hl := h (p.eval s) (m.eval s)
    exact stores_more ((wire_space _ _).product (wire_space _ _))
      ((Nat.add_le_add hl hl).trans (by omega))
  | pair _ p =>
    change Stores (Pair (min (p.eval s) s.width)) _
    exact stores_more (pair_space _) (by nlinarith [min_le_right (p.eval s) s.width])
  | meter _ p =>
    change Stores (Word (min (p.eval s) s.width)) _
    exact stores_more (word_space _) ((min_le_right _ _).trans (by nlinarith))

end LinearQFT.Control
