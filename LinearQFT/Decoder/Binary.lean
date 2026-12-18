import LinearQFT.Decoder.Stack

/-! Termination on arbitrary syndromes and exact recovery of sparse masks. -/

namespace LinearQFT.Decoder
open Finset
open scoped symmDiff

variable {m h d D : ℕ}

@[simp] theorem xor_empty (S : Mask m) : S ∆ (∅ : Mask m) = S := by
  ext i
  simp [mem_symmDiff]

def budget (m h d D : ℕ) := m + (d*D+1)*h

namespace Graph

variable {G : Graph m h}

def result (G : Graph m h) (d D : ℕ) (r : Mask h) : Cursor m h :=
  G.run (budget m h d D) (start m r)

def binary (G : Graph m h) (d D : ℕ) (r : Mask h) : Mask m :=
  let t := G.result d D r
  if t.unsat = ∅ then t.guess else ∅

theorem start_budget (m d D : ℕ) (r : Mask h) :
    remaining d D (start m r) ≤ budget m h d D := by
  simp only [remaining, start, List.length_finRange, budget]
  have hr : r.card ≤ h := by simpa using card_le_univ r
  gcongr

theorem start_covered (G : Graph m h) (r : Mask h) : G.covered (start m r) :=
  fun i _ => List.mem_finRange i

theorem binary_worst_case (hr : G.Regular d) (hb : G.Bounded D) (r : Mask h) :
    let t := G.result d D r
    t.unsat = r ∆ G.syndrome t.guess ∧ (∀ i, ¬ G.eligible t.unsat i) ∧ t.stack = [] ∧
    t.flips ≤ h ∧ t.visits ≤ budget m h d D := by
  let I := fun s : Cursor m h => s.unsat = r ∆ G.syndrome s.guess
  have hn : ∀ s i rest, s.stack = i :: rest → I s → I (G.visit s i rest) := by
    intro s i rest _ hi
    unfold I at *
    by_cases h : G.eligible s.unsat i
    · rw [visit, if_pos h]
      simp only [hi, syndrome_xor, syndrome_singleton, symmDiff_assoc]
    · rw [visit, if_neg h]
      exact hi
  have hi : I (start m r) := by simp [I, start]
  have hb' := start_budget m d D r
  obtain ⟨hl,he,hs,hfl,hv⟩ := run_spec hr hb I hn _ _ hi (G.start_covered r) hb'
  refine ⟨hl,he,hs,?_,?_⟩
  · have hc : r.card ≤ h := by simpa using card_le_univ r
    exact (Nat.le_add_right _ _).trans (hfl.trans (by simpa [start] using hc))
  · exact hv.trans (by simpa [start] using hb')

/-- The state invariant needed even for a flip on a correct bit. -/
def invariant (G : Graph m h) (d : ℕ) (X : Mask m) (t : Cursor m h) : Prop :=
  t.unsat = G.syndrome (X ∆ t.guess) ∧
  (X ∆ t.guess).card + t.unsat.card ≤ (d+1)*X.card

theorem invariant_start (hr : G.Regular d) (X : Mask m) :
    G.invariant d X (start m (G.syndrome X)) := by
  simp only [invariant, start, xor_empty, add_mul, one_mul]
  have hh := initial_bound hr X
  simpa [add_comm] using hh

theorem invariant_next (G : Graph m h) (d : ℕ) (X : Mask m) (s : Cursor m h)
    (i : Fin m) (rest : List (Fin m)) (_ : s.stack = i :: rest)
    (hi : G.invariant d X s) : G.invariant d X (G.visit s i rest) := by
  by_cases hh : G.eligible s.unsat i
  · obtain ⟨he,hc⟩ := hi
    have hu := hh
    rw [he] at hu hc
    simp only [invariant, visit, if_pos hh, ← symmDiff_assoc]
    have hnew : s.unsat ∆ G.col i = G.syndrome (X ∆ s.guess ∆ {i}) := by
      rw [he, syndrome_xor G (X ∆ s.guess), syndrome_singleton]
    exact ⟨hnew, by rw [hnew]; exact (potential hu).trans hc⟩
  · simpa only [invariant, visit, if_neg hh] using hi

theorem binary_correct {r : ℝ} (hd : 0 < d) (hr : G.Regular d) (hb : G.Bounded D)
    (he : G.Expands d r) {X : Mask m} (hs : (↑((d+1)*X.card) : ℝ) ≤ r) :
    G.binary d D (G.syndrome X) = X := by
  let t := G.result d D (G.syndrome X)
  have hh : G.invariant d X t ∧ (∀ i, ¬ G.eligible t.unsat i) := by
    have H := G.run_spec hr hb (G.invariant d X) (G.invariant_next d X) _ _
      (invariant_start hr X) (G.start_covered _) (start_budget m d D _)
    exact ⟨H.1,H.2.1⟩
  obtain ⟨⟨heq,hsize⟩,hn⟩ := hh
  have hb' : (↑(X ∆ t.guess).card : ℝ) ≤ r := by
    refine le_trans (Nat.cast_le.mpr ?_) hs
    exact le_trans (Nat.le_add_right _ _) hsize
  have hz : X ∆ t.guess = ∅ := by
    by_contra hne
    obtain ⟨i,_,hf⟩ := progress hd hr he hb' hne
    rw [heq] at hn
    exact hn i hf
  have hu : t.unsat = ∅ := by rw [heq, hz, syndrome_empty]
  change (if t.unsat = ∅ then t.guess else ∅) = X
  rw [if_pos hu, (symmDiff_eq_empty.mp hz).symm]

end Graph
end LinearQFT.Decoder
