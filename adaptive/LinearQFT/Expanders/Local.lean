import LinearQFT.Expanders.Trap

/-! One fixed finite table expands every sufficiently small set of labels. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

namespace Local

variable {X : Type} [Fintype X] [DecidableEq X] {B : ℕ}

def Good (g : Table X B) : Prop :=
  ∀ S : Finset X, (S.card:ℝ) ≤ radius * Fintype.card X → 30*S.card ≤ (checks g S).card

def bad (X : Type) [Fintype X] [DecidableEq X] (B s : ℕ) :=
  if (s:ℝ) ≤ radius * Fintype.card X then
    (powersetCard s (univ : Finset X)).biUnion fun S =>
      (powersetCard (30*s) (univ : Finset (Check B))).biUnion fun T => captured S T
  else ∅

theorem union_bound {I Y : Type} [DecidableEq Y] (s : Finset I) (f : I → Finset Y)
    {r : ℝ} (h : ∀ i ∈ s, ((f i).card:ℝ) ≤ r) :
    ((s.biUnion f).card:ℝ) ≤ s.card*r := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum h).trans_eq (by simp)

theorem bad_bound (hb : 0 < B) (hd : Fintype.card X = 4096*B) (s : ℕ) :
    ((bad X B s).card:ℝ) ≤ (1/4:ℝ)^s * Fintype.card (Table X B) := by
  rw [bad]
  split
  · next hs =>
    have hh := mul_le_mul_of_nonneg_right (one_level hb hd hs)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Table X B)))
    simp only [mul_assoc] at hh
    refine le_trans ?_ hh
    have hc : (powersetCard s (univ : Finset X)).card = (Fintype.card X).choose s := by
      rw [card_powersetCard,card_univ]
    rw [← hc]
    apply union_bound
    intro S hS
    have hu : (powersetCard (30*s) (univ : Finset (Check B))).card = (32*B : ℕ).choose (30*s) :=
      by simp [card_powersetCard,Check]
    rw [← hu]
    apply union_bound
    intro T hT
    have hr := trapped S T hb
    rw [(mem_powersetCard.mp hS).2,(mem_powersetCard.mp hT).2] at hr
    push_cast at hr
    exact hr
  · simp only [card_empty,Nat.cast_zero]; positivity

theorem enough (X : Type) [Fintype X] [DecidableEq X] (B : ℕ)
    (hb : 0 < B) (hd : Fintype.card X = 4096*B) : ∃ g : Table X B, Good g := by
  letI : NeZero B := ⟨hb.ne'⟩
  let s := range (Fintype.card X)
  let E := s.biUnion (fun j => bad X B (j+1))
  have hl : E.card < Fintype.card (Table X B) := by
    have hh : (E.card:ℝ) ≤ ∑ j ∈ s, (1/4:ℝ)^(j+1) * Fintype.card (Table X B) := by
      unfold E
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      exact sum_le_sum (fun j _ => bad_bound hb hd (j+1))
    rw [← sum_mul] at hh
    exact Nat.cast_lt.mp (hh.trans_lt (mul_lt_of_lt_one_left (by positivity) (series _)))
  obtain ⟨g,hg⟩ : ∃ g, g ∉ E := by
    by_contra! h
    exact hl.not_ge (by simpa using card_le_card (show univ ⊆ E from fun x _ => h x))
  refine ⟨g,?_⟩
  intro S hs
  by_contra! h
  have hc : 30*S.card ≤ (univ : Finset (Check B)).card := by
    have ht := hs.trans (mul_le_mul_of_nonneg_right radius_small (by positivity))
    rw [hd] at ht
    push_cast at ht
    have h₁ : S.card ≤ B := by exact_mod_cast (show (S.card:ℝ) ≤ B by linarith)
    simp only [Check,card_univ,Fintype.card_prod,Fintype.card_fin]; omega
  obtain ⟨T,ht,hu,he⟩ := exists_subsuperset_card_eq (subset_univ (checks g S)) h.le hc
  have hn := card_le_univ S
  have hp : 0 < S.card := by omega
  apply hg
  refine mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hp,bad,if_pos hs]
  exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨hu,he⟩,mem_filter.mpr ⟨mem_univ _,ht⟩⟩⟩

end Local

end LinearQFT.Expanders
