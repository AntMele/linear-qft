import UnitaryQFT.Decoder.Trees

/-! Appendix F. Each bucket reports the parity and the XOR of local
addresses. Outside the recursively defined bad set at least five
of the nine reports are reliable for the bit in question. -/
noncomputable section
namespace UnitaryQFT.Voting
open Finset
open scoped Classical symmDiff

abbrev Color := Fin 9

/-- At scale u a color partitions the positions into buckets with
8u-bit local addresses. Only positive scales are queried. -/
structure Partitions (I : Type) [DecidableEq I] where
  bucket : ℕ → Color → I → Finset I
  mem : ∀ u c i, i ∈ bucket u c i
  same : ∀ u c i j, j ∈ bucket u c i → bucket u c j = bucket u c i
  size : ∀ u c i, (bucket u c i).card ≤ 2^(8*u)
  addr : (u : ℕ) → Color → I → Fin (8*u) → ZMod 2
  unique : ∀ u c i j, j ∈ bucket u c i → addr u c i = addr u c j → i = j

namespace Partitions
variable {I : Type} [DecidableEq I] (P : Partitions I)

def moves (u : ℕ) (i : I) := univ.biUnion (fun c => (P.bucket u c i).erase i)

theorem moves_le (u : ℕ) (i : I) : (P.moves u i).card ≤ 2^(4+8*u) := by
  calc
    _ ≤ ∑ c, ((P.bucket u c i).erase i).card := card_biUnion_le
    _ ≤ ∑ _ : Color, 2^(8*u) := sum_le_sum fun c _ => (card_erase_le).trans (P.size u c i)
    _ = 9*2^(8*u) := by simp [Color]
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (by decide)

def reports (u : ℕ) (E : Finset I) (c : Color) (i : I) :=
  let b := E ∩ P.bucket u c i
  (b.card % 2, ∑ j ∈ b, P.addr u c j)

def votes (u : ℕ) (E : Finset I) (i : I) : Finset Color :=
  univ.filter (fun c => P.reports u E c i = (1,P.addr u c i))

def conflicts (u : ℕ) (A : Finset I) (i : I) : Finset Color :=
  univ.filter (fun c => ∃ j ∈ P.bucket u c i, j ≠ i ∧ j ∈ A)

theorem clean {u : ℕ} {E A : Finset I} {c : Color} {i : I}
    (hEA : E ⊆ A) (hc : c ∉ P.conflicts u A i) :
    c ∈ P.votes u E i ↔ i ∈ E := by
  have he : ∀ j ∈ E ∩ P.bucket u c i, j = i := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
    by_contra hn
    exact hc (mem_filter.mpr ⟨mem_univ _,j,h₂,hn,hEA h₁⟩)
  by_cases hi : i ∈ E
  · have hb : E ∩ P.bucket u c i = {i} := by
      ext j
      exact ⟨fun h => mem_singleton.mpr (he j h), fun h =>
        by rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨hi,P.mem u c i⟩⟩
    simp [votes,reports,hb,hi]
  · have hb : E ∩ P.bucket u c i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun j hj => hi (he j hj ▸ (mem_inter.mp hj).1)
    simp [votes,reports,hb,hi]

theorem majority {u : ℕ} {E A : Finset I} {i : I}
    (hEA : E ⊆ A) (hc : (P.conflicts u A i).card < 5) :
    5 ≤ (P.votes u E i).card ↔ i ∈ E := by
  by_cases hi : i ∈ E
  · have hv : (univ : Finset Color) ⊆ P.conflicts u A i ∪ P.votes u E i := by
      intro c _
      by_cases h : c ∈ P.conflicts u A i
      · exact mem_union_left _ h
      · exact mem_union_right _ ((P.clean hEA h).mpr hi)
    have h := (card_le_card hv).trans (card_union_le _ _)
    rw [show (univ : Finset Color).card = 9 by simp [Color]] at h
    exact iff_of_true (by omega) hi
  · have hv : P.votes u E i ⊆ P.conflicts u A i := by
      intro c h
      by_contra hn
      exact hi ((P.clean hEA hn).mp h)
    have := card_le_card hv
    exact iff_of_false (by omega) hi

variable [Fintype I]

def residual (E : Finset I) : ℕ → Finset I
  | 0 => E
  | u+1 => let D := residual E u
           D ∆ univ.filter (fun i => 5 ≤ (P.votes (u+1) D i).card)

def bad (E : Finset I) : ℕ → Finset I
  | 0 => E
  | u+1 => univ.filter (fun i => 5 ≤ (P.conflicts (u+1) (bad E u) i).card)

/-- The inclusion Eᵤ ⊆ Aᵤ, for every initial support and every round. -/
theorem residual_subset (E : Finset I) (u : ℕ) : P.residual E u ⊆ P.bad E u := by
  induction u with
  | zero => exact Subset.rfl
  | succ u ih =>
    intro i hi
    rw [bad,mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_contra! h
    have hv := P.majority ih h
    simp only [residual,mem_symmDiff,mem_filter,mem_univ,true_and,hv] at hi
    tauto

end Partitions
end UnitaryQFT.Voting
