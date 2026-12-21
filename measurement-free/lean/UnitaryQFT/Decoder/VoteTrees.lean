import UnitaryQFT.Decoder.Vote

/-! Building full binary witnesses. A leading pair forbids at most
two colors. After choosing one child, we may forbid its two colors
as well when choosing its sibling. Five witnesses always suffice. -/

noncomputable section
namespace UnitaryQFT.Voting
open Finset

abbrev Mate (I : Type) := ℕ → Color → I → I → Color

namespace Partitions
variable {I : Type} [DecidableEq I] (P : Partitions I) (mate : Mate I)
    {t u : ℕ} {i j : I} {c : Color}

def ban (mate : Mate I) (u : ℕ) (c : Color) (i j : I) : Finset Color :=
  {c,mate u c i j}

omit [DecidableEq I] in
theorem ban_size (u : ℕ) (c : Color) (i j : I) : (ban mate u c i j).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

def Step (u : ℕ) (c : Color) (i j : I) := j ∈ P.bucket u c i ∧ j ≠ i

theorem step_move (h : P.Step u c i j) : j ∈ P.moves u i :=
  mem_biUnion.mpr ⟨c,mem_univ _,mem_erase.mpr ⟨h.2,h.1⟩⟩

/-- A downward path from i to z. The first step avoids F and each
subsequent step avoids the two colors of the last leading pair. -/
def Path : ℕ → I → Finset Color → I → Prop
  | 0, i, _, z => i = z
  | u+1, i, F, z => ∃ c ∉ F, ∃ j, P.Step (u+1) c i j ∧
      Path u j (ban mate (u+1) c i j) z

/-- The only geometric assumption. Two paths diverging at a node
with distinct, non-reversed leading pairs have different endpoints. -/
def Separated (t : ℕ) :=
  ∀ u < t, ∀ i c d l r, P.Step (u+1) c i l → P.Step (u+1) d i r →
    c ≠ d → (c,mate (u+1) c i l) ≠ (mate (u+1) d i r,d) →
    ∀ z, P.Path mate u l (ban mate (u+1) c i l) z →
      P.Path mate u r (ban mate (u+1) d i r) z → False

theorem next_child {A : Finset I} (h : 5 ≤ (P.conflicts u A i).card)
    {F : Finset Color} (hf : F.card ≤ 4) :
    ∃ c ∉ F, ∃ j, P.Step u c i j ∧ j ∈ A := by
  have hn : ¬ P.conflicts u A i ⊆ F := fun he => by
    have := card_le_card he
    omega
  obtain ⟨c,hc,hout⟩ := not_subset.mp hn
  obtain ⟨j,hb,hne,hj⟩ := (mem_filter.mp hc).2
  exact ⟨c,hout,j,⟨hb,hne⟩,hj⟩

variable [Fintype I] {E : Finset I}

/-- In addition to the leaf count we retain paths to each leaf.
These paths make the two recursive witnesses disjoint. -/
theorem bad_tree (sep : P.Separated mate t) (hu : u ≤ t)
    (hi : i ∈ P.bad E u) {F : Finset Color} (hf : F.card ≤ 2) :
    ∃ S ∈ witnesses P.moves u i, S.card = 2^u ∧ S ⊆ E ∧
      ∀ z ∈ S, P.Path mate u i F z := by
  induction u generalizing i F with
  | zero =>
    exact ⟨{i},by simp [witnesses],by simp,singleton_subset_iff.mpr hi,
      fun z hz => (mem_singleton.mp hz).symm⟩
  | succ u ih =>
    rw [bad] at hi
    have h := (mem_filter.mp hi).2
    obtain ⟨c,hc,l,hleft,hl⟩ := P.next_child h (hf.trans (by decide))
    have hb : (F ∪ ban mate (u+1) c i l).card ≤ 4 :=
      (card_union_le _ _).trans (Nat.add_le_add hf (ban_size _ _ _ _ _))
    obtain ⟨d,hd,r,hright,hr⟩ := P.next_child h hb
    have hd' : d ∉ F := fun h => hd (mem_union_left _ h)
    have hcd : c ≠ d := by
      rintro rfl
      exact hd (mem_union_right _ (mem_insert_self _ _))
    have hn : (c,mate (u+1) c i l) ≠ (mate (u+1) d i r,d) := by
      intro he
      exact hd (mem_union_right _ (mem_insert_of_mem (by
        exact mem_singleton.mpr (congrArg Prod.snd he).symm)))
    obtain ⟨A,hA,hca,ha,pa⟩ := ih (by omega) hl (ban_size mate (u+1) c i l)
    obtain ⟨B,hB,hcb,hb,pb⟩ := ih (by omega) hr (ban_size mate (u+1) d i r)
    have hdis : Disjoint A B := disjoint_left.mpr fun z he hf =>
      sep u hu i c d l r hleft hright hcd hn z (pa z he) (pb z hf)
    refine ⟨A ∪ B,?_,?_,union_subset ha hb,?_⟩
    · rw [witnesses]
      exact mem_biUnion.mpr ⟨l,P.step_move hleft,mem_biUnion.mpr ⟨r,P.step_move hright,
        mem_biUnion.mpr ⟨A,hA,mem_image.mpr ⟨B,hB,rfl⟩⟩⟩⟩
    · rw [card_union_of_disjoint hdis,hca,hcb,pow_succ]; omega
    · intro z hz
      rw [Path]
      rcases mem_union.mp hz with he|he
      · exact ⟨c,hc,l,hleft,pa z he⟩
      · exact ⟨d,hd',r,hright,pb z he⟩

theorem residual_tree (sep : P.Separated mate t) (hi : i ∈ P.residual E t) :
    ∃ S ∈ witnesses P.moves t i, S.card = 2^t ∧ S ⊆ E := by
  obtain ⟨S,hS,hc,he,_⟩ := P.bad_tree mate sep (le_refl t) (P.residual_subset E t hi)
    (F:=∅) (by simp)
  exact ⟨S,hS,hc,he⟩

end Partitions
end UnitaryQFT.Voting
