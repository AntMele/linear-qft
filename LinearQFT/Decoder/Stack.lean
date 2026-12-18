import LinearQFT.Decoder.Progress

/-!
A concrete worklist for the binary decoder. Initially inspect every bit.
When a bit flips, place the bits sharing any of its checks back on the
stack. Repeated entries are harmless. A pop recomputes the vote count
from the column, so the procedure never searches all m entries for a pivot.
The counters are for the proof of the worst-case running time.
-/

namespace LinearQFT.Decoder
open Finset
open scoped symmDiff

variable {m h d D : ℕ}

structure Cursor (m h : ℕ) where
  guess : Mask m
  unsat : Mask h
  stack : List (Fin m)
  flips : ℕ
  visits : ℕ

def start (m : ℕ) (r : Mask h) : Cursor m h :=
  ⟨∅, r, List.finRange m, 0, 0⟩

namespace Graph

variable {G : Graph m h}

def affected (G : Graph m h) (i : Fin m) : Mask m :=
  (G.col i).biUnion G.row

theorem affected_bound (hr : G.Regular d) (hb : G.Bounded D) (i : Fin m) :
    (G.affected i).card ≤ d*D := by
  refine card_biUnion_le.trans ((sum_le_sum (fun j (_ : j ∈ G.col i) => hb j)).trans ?_)
  simp [hr i]

theorem unchanged (i j : Fin m) (hj : j ∉ G.affected i) (U : Mask h) :
    G.eligible (U ∆ G.col i) j ↔ G.eligible U j := by
  have he : (U ∆ G.col i) ∩ G.col j = U ∩ G.col j := by
    ext k
    by_cases hk : k ∈ G.col j
    · have hnot : k ∉ G.col i :=
        fun hki => hj (mem_biUnion.mpr ⟨k,hki,(G.mem_row j k).mpr hk⟩)
      simp [mem_symmDiff, hnot]
    · simp [hk]
  unfold eligible votes
  rw [he]

def visit (G : Graph m h) (s : Cursor m h) (i : Fin m) (rest : List (Fin m)) :
    Cursor m h :=
  if G.eligible s.unsat i then
    ⟨s.guess ∆ {i}, s.unsat ∆ G.col i, (G.affected i).sort (· ≤ ·) ++ rest,
      s.flips + 1, s.visits + 1⟩
  else
    { s with stack := rest, visits := s.visits + 1 }

def run (G : Graph m h) : ℕ → Cursor m h → Cursor m h
  | 0, s => s
  | k+1, s => match s.stack with
    | [] => s
    | i :: rest => G.run k (G.visit s i rest)

def covered (G : Graph m h) (s : Cursor m h) : Prop :=
  ∀ i, G.eligible s.unsat i → i ∈ s.stack

theorem next_covered {s : Cursor m h} (hc : G.covered s)
    {i : Fin m} {rest : List (Fin m)} (hs : s.stack = i :: rest) :
    G.covered (G.visit s i rest) := by
  intro j hj
  by_cases hh : G.eligible s.unsat i
  · simp only [visit, if_pos hh, List.mem_append, mem_sort] at hj ⊢
    by_cases h : j ∈ G.affected i
    · exact .inl h
    · have hj' := (G.unchanged i j h s.unsat).mp hj
      have hh' := hc _ hj'
      rw [hs, List.mem_cons] at hh'
      rcases hh' with e|k
      · subst j
        have hn : (G.col i).Nonempty := card_pos.mp (by
          by_contra! hz
          have hl := card_le_card (inter_subset_right (s₁ := s.unsat) (s₂ := G.col i))
          unfold eligible votes at hh
          omega)
        obtain ⟨k,hk⟩ := hn
        exact False.elim (h (mem_biUnion.mpr ⟨k,hk,(G.mem_row i k).mpr hk⟩))
      · exact .inr k
  · simp only [visit, if_neg hh] at hj ⊢
    have hh' := hc j hj
    rw [hs, List.mem_cons] at hh'
    rcases hh' with e|k
    · subst j; exact False.elim (hh hj)
    · exact k

def remaining (d D : ℕ) (s : Cursor m h) :=
  s.stack.length + (d*D+1)*s.unsat.card

theorem visit_budget (hr : G.Regular d) (hb : G.Bounded D) {s : Cursor m h}
    {i : Fin m} {rest : List (Fin m)} (hs : s.stack = i :: rest) :
    remaining d D (G.visit s i rest) < remaining d D s ∧
    (G.visit s i rest).flips + (G.visit s i rest).unsat.card ≤ s.flips + s.unsat.card ∧
    (G.visit s i rest).visits = s.visits + 1 := by
  unfold visit remaining
  split
  · next hf =>
      have h := decreases hf
      have hn := Nat.mul_le_mul_left (d*D+1)
        (show (s.unsat ∆ G.col i).card + 1 ≤ s.unsat.card from h)
      rw [Nat.mul_add, Nat.mul_one] at hn
      have ha := G.affected_bound hr hb i
      simp only [hs, List.length_append, List.length_cons, length_sort]
      exact ⟨by omega, by omega, trivial⟩
  · simp [hs]

/-- Every intermediate cursor is constrained by this invariant argument.
The result includes termination and explicit bounds on flips and visits. -/
theorem run_spec (hr : G.Regular d) (hb : G.Bounded D)
    (I : Cursor m h → Prop)
    (next : ∀ s i rest, s.stack = i :: rest → I s → I (G.visit s i rest))
    (fuel : ℕ) (s : Cursor m h) (hi : I s) (hc : G.covered s)
    (hf : remaining d D s ≤ fuel) :
    let t := G.run fuel s
    I t ∧ (∀ i, ¬ G.eligible t.unsat i) ∧ t.stack = [] ∧
      t.flips + t.unsat.card ≤ s.flips + s.unsat.card ∧
      t.visits ≤ s.visits + remaining d D s := by
  induction fuel generalizing s with
  | zero =>
    have hs : s.stack = [] := List.length_eq_zero_iff.mp
      (by unfold remaining at hf; omega)
    simp only [run]
    exact ⟨hi, fun i h => by simpa [hs] using hc i h, hs, le_rfl, Nat.le_add_right _ _⟩
  | succ k ih =>
    rw [run]
    cases hs : s.stack with
    | nil =>
      exact ⟨hi, fun i h => by simpa [hs] using hc i h, hs, le_rfl, Nat.le_add_right _ _⟩
    | cons i rest =>
      obtain ⟨ha,hb',hv⟩ := visit_budget hr hb hs
      obtain ⟨ht,hn,hs',hfl,hv'⟩ := ih (G.visit s i rest) (next s i rest hs hi)
        (next_covered hc hs) (by omega)
      exact ⟨ht,hn,hs',hfl.trans hb',hv'.trans (by omega)⟩

end Graph
end LinearQFT.Decoder
