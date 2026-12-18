import LinearQFT.Stream.Split

/-!
A consumer takes the data register and one pair of resource registers.
Its action on correlated inputs is part of the definition. Supplying a
fresh ideal Choi vector to each consumer defines the comparison process.
-/

noncomputable section
namespace LinearQFT
open Resource Matrix Factory

structure Slot (p : ℕ) (A : Type) [Fintype A] where
  use : Process (A × Pair p) A
  tp : use.TP

namespace Slot
variable {A : Type} [Fintype A] [DecidableEq A] {p : ℕ}

def supplied (s : Slot p A) (v : Ket (Pair p)) : Process A A :=
  ⟨s.use.Outcome, fun o => s.use.K o * appendKet A v⟩

theorem supplied_tp (s : Slot p A) {v : Ket (Pair p)} (h : len v = 1) :
    (s.supplied v).TP := by
  intro x
  simp only [supplied, ← mulVec_mulVec, s.tp _, append_iso h x]

theorem supplied_act (s : Slot p A) (v : Ket (Pair p)) (X : Sq A) :
    (s.supplied v).act X = s.use.act (tensor X (pureState v)) := by
  rw [← append_act]
  simp only [Process.act, supplied, conjTranspose_mul, Matrix.mul_assoc]

def ideal : List (Slot p A) → Process A A
  | [] => Process.single 1
  | s :: t => (s.supplied (choi p)).seq (ideal t)

theorem ideal_tp (l : List (Slot p A)) : (ideal l).TP := by
  induction l with
  | nil => exact Process.TP.single iso_one
  | cons s t ih => exact (s.supplied_tp (choi_norm _)).seq ih

@[simp] theorem ideal_nil (X : Sq A) :
    (ideal ([] : List (Slot p A))).act X = X := by simp [ideal]

theorem ideal_append (l r : List (Slot p A)) (X : Sq A) :
    (ideal (l ++ r)).act X = (ideal r).act ((ideal l).act X) := by
  induction l generalizing X with
  | nil => simp
  | cons s t ih => rw [List.cons_append, ideal, ideal, Process.seq_act, Process.seq_act, ih]

theorem ideal_partition (l : List (Slot p A)) (k : ℕ) (X : Sq A) :
    (ideal (l.drop k)).act ((ideal (l.take k)).act X) = (ideal l).act X := by
  rw [← ideal_append, List.take_append_drop]

/-- Unpack just the next resource, leaving the rest in a separate register. -/
def pop (A : Type) [Fintype A] [DecidableEq A] (p k : ℕ) :
    Process (A × Wires p (k+1)) ((A × Pair p) × Wires p k) :=
  ((Process.single (perm (splitFirst p k))).afterLeft A).seq
    (Process.single (perm (Equiv.prodAssoc _ _ _).symm))

theorem pop_tp (p k : ℕ) : (pop A p k).TP :=
  ((Process.TP.single (perm_iso _)).afterLeft A).seq (Process.TP.single (perm_iso _))

theorem pop_clean (X : Sq A) (p k : ℕ) :
    (pop A p k).act (tensor X (pureState (clean p (k+1)))) =
      tensor (tensor X (pureState (choi p))) (pureState (clean p k)) := by
  rw [pop, Process.seq_act, Process.act_right, Process.single_act (perm (splitFirst p k)),
    pure_evolve, clean_first,
    ← pair_state, unassoc_tensor]

/-- Consume at most k slots, discarding the unused part of the batch. -/
def feed : (k : ℕ) → List (Slot p A) → Process (A × Wires p k) A
  | 0, _ => readRight _ _
  | _+1, [] => readRight _ _
  | k+1, s :: t => (pop A p k).seq ((s.use.withRef (Wires p k)).seq (feed k t))

theorem feed_tp (k : ℕ) (l : List (Slot p A)) : (feed k l).TP := by
  induction k generalizing l with
  | zero => exact readRight_tp
  | succ k ih =>
    cases l with
    | nil => exact readRight_tp
    | cons s t => exact (pop_tp _ _).seq ((s.tp.withRef _).seq (ih t))

theorem feed_clean (k : ℕ) (l : List (Slot p A)) (hl : l.length ≤ k) (X : Sq A) :
    (feed k l).act (tensor X (pureState (clean p k))) = (ideal l).act X := by
  induction k generalizing l X with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    rw [feed, discard_right X (clean_norm _ _), ideal_nil]
  | succ k ih =>
    cases l with
    | nil => rw [feed, discard_right X (clean_norm _ _), ideal_nil]
    | cons s t =>
      rw [feed, Process.seq_act, pop_clean, Process.seq_act, Process.act_tensor,
        ih t (by simpa using hl), ideal, Process.seq_act, supplied_act]

end Slot
end LinearQFT
