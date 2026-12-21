import UnitaryQFT.Decoder.VoteLayer

/-! Compact records for the backward pass of Appendix F. Assign each
position to one color, keeping at most one position in a bucket of
that color. The assignment is computed by removing all positions
isolated in at least one of their current buckets. -/

noncomputable section
namespace UnitaryQFT.Voting.Partitions
open LinearQFT Finset
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {s u v t : ℕ} (P : Partitions I)

/-- At scale s the record of i is stored in the bucket of color a i. -/
def Fits (s : ℕ) (E : Finset I) (a : I → Color) :=
  ∀ i ∈ E, ∀ j ∈ E, a i = a j → j ∈ P.bucket s (a i) i → i = j

omit [Fintype I] in
theorem nested (D : P.Refinement) (hs : 1 ≤ s) (hu : s ≤ u) (c : Color) (i : I) :
    P.bucket s c i ⊆ P.bucket u c i := by
  induction u,hu using Nat.le_induction with
  | base => exact Subset.rfl
  | succ u hu ih =>
    refine ih.trans ?_
    cases u with
    | zero => omega
    | succ u =>
      have hi := P.mem (u+2) c i
      rw [← D.cover] at hi
      obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
      rw [P.same _ _ j i hij, ← D.cover]
      exact subset_biUnion_of_mem (P.bucket _ c) hj

def least (S : Finset Color) := if h : S.Nonempty then S.min' h else 0

theorem least_mem {S : Finset Color} (h : S.Nonempty) : least S ∈ S := by
  rw [least,dif_pos h]
  exact min'_mem S h

def flips (u : ℕ) (E : Finset I) := univ.filter (fun i => 5 ≤ (P.votes u E i).card)

def voter (u : ℕ) (E : Finset I) (i : I) := least (P.votes u E i)

theorem flips_fit (u : ℕ) (E : Finset I) :
    P.Fits u (P.flips u E) (P.voter u E) := by
  have voting (i : I) (hi : i ∈ P.flips u E) :
      P.reports u E (P.voter u E i) i = (1,P.addr u (P.voter u E i) i) := by
    have := (mem_filter.mp hi).2
    exact (mem_filter.mp (least_mem (S:=P.votes u E i) (card_pos.mp (by omega)))).2
  intro i hi j hj ha hb
  have hj' := voting j hj
  rw [← ha] at hj'
  apply P.unique _ _ _ _ hb
  have he : P.reports u E (P.voter u E i) i = P.reports u E (P.voter u E i) j := by
    unfold reports
    rw [P.same _ _ i j hb]
  exact congrArg Prod.snd ((voting i hi).symm.trans (he.trans hj'))

def isolated (u : ℕ) (S : Finset I) (i : I) := univ \ P.conflicts u S i

def leftOver (u : ℕ) (S : Finset I) := S.filter fun i => P.isolated u S i = ∅

theorem leftover_bad {S E : Finset I} (h : S ⊆ P.bad E u) :
    P.leftOver (u+1) S ⊆ P.bad E (u+1) := by
  intro i hi
  rw [bad,mem_filter]
  refine ⟨mem_univ _,?_⟩
  have he : P.conflicts (u+1) (P.bad E u) i = univ := by
    apply eq_univ_of_forall
    intro c
    have hc : c ∈ P.conflicts (u+1) S i := by
      by_contra hn
      have hh : c ∈ P.isolated (u+1) S i := mem_sdiff.mpr ⟨mem_univ _,hn⟩
      rw [(mem_filter.mp hi).2] at hh
      exact notMem_empty _ hh
    obtain ⟨j,hj,hji,hj'⟩ := (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ _,j,hj,hji,h hj'⟩
  simp [he,Color]

/-- At each step we assign every isolated position to its lowest
available color. A position with no such color goes to the next scale.
The default assignment is only used on a failure. -/
def assign (P : Partitions I) : ℕ → ℕ → Finset I → I → Color
  | _, 0, _, _ => 0
  | u, n+1, S, i =>
    if i ∈ P.leftOver (u+1) S then assign P (u+1) n (P.leftOver (u+1) S) i
    else least (P.isolated (u+1) S i)

theorem assign_fit (D : P.Refinement) {S E : Finset I} (h : S ⊆ P.bad E u)
    {n : ℕ} (he : P.bad E (u+n) = ∅) :
    P.Fits (u+1) S (P.assign u n S) := by
  induction n generalizing u S with
  | zero =>
    rw [Nat.add_zero] at he
    rw [he] at h
    intro i hi
    exact (notMem_empty _ (h hi)).elim
  | succ n ih =>
    have hf := ih (P.leftover_bad h) (by rwa [show u+1+n = u+(n+1) by omega])
    intro i hi j hj ha hb
    by_contra hn
    have h₀ (x : I) (hx : x ∈ S) (y : I) (hy : y ∈ S) (hne : x ≠ y)
        (hyx : y ∈ P.bucket (u+1) (P.assign u (n+1) S x) x) :
        x ∈ P.leftOver (u+1) S := by
      by_contra h'
      have hn' : (P.isolated (u+1) S x).Nonempty :=
        nonempty_iff_ne_empty.mpr fun h'' => h' (mem_filter.mpr ⟨hx,h''⟩)
      rw [assign,if_neg h'] at hyx
      exact (mem_sdiff.mp (least_mem hn')).2
        (mem_filter.mpr ⟨mem_univ _,y,hyx,hne.symm,hy⟩)
    have hi' := h₀ i hi j hj hn hb
    have hj' := h₀ j hj i hi (Ne.symm hn) (by
      rw [← ha,P.same _ _ i j hb]
      exact P.mem _ _ _)
    rw [assign,if_pos hi',assign,if_pos hj'] at ha
    rw [assign,if_pos hi'] at hb
    exact hn (hf i hi' j hj' ha (P.nested D (by omega) (by omega) _ _ hb))

end UnitaryQFT.Voting.Partitions
