import LinearQFT.Hardware.Move

/-! Route through a fresh frame, so the final locations can overlap the current ones arbitrarily. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

variable {A : Type} [Reg A] {S T : Set Wire} {x y z : Frame A}

theorem fresh (ht : T.Finite) (hx : Function.Injective x) (h : 2*width A ≤ T.ncard) :
    ∃ z : Frame A, Owned (T \ Set.range x) z := by
  apply allocate _ ht.diff
  have hh : T.ncard ≤ (T \ Set.range x).ncard + (Set.range x).ncard := by
    refine le_trans ?_ (Set.ncard_union_le _ _)
    rw [Set.diff_union_self]
    exact Set.ncard_le_ncard Set.subset_union_left (ht.union (Set.finite_range x))
  rw [Set.ncard_range_of_injective hx,Nat.card_eq_fintype_card] at hh
  unfold width at *
  omega

theorem return_space (hx : Good S x) (he : S ∪ Set.range x = T ∪ Set.range y)
    (hz : Owned (T \ Set.range x) z) :
    Owned ((T \ Set.range z) ∪ Set.range y) x ∧
    ((((T \ Set.range z) ∪ Set.range y) \ Set.range x) ∪ Set.range z) = S := by
  have hxs : ∀ a, a ∈ Set.range x → a ∉ S := by
    rintro a ⟨i,rfl⟩
    exact hx.2 i
  have ha (a : Wire) : a ∈ S ∨ a ∈ Set.range x ↔ a ∈ T ∨ a ∈ Set.range y :=
    Set.ext_iff.mp he a
  have hb (a : Wire) : a ∈ Set.range z → a ∈ T ∧ a ∉ Set.range x := fun h => hz.2 h
  constructor
  · refine ⟨hx.1,?_⟩
    intro a h
    have := ha a
    have := hb a
    simp only [Set.mem_union,Set.mem_diff]
    tauto
  · ext a
    have := ha a
    have := hb a
    have := hxs a
    simp only [Set.mem_union,Set.mem_diff]
    tauto

variable [Fintype A] [DecidableEq A]

theorem return_to (hx : Good S x) (he : S ∪ Set.range x = T ∪ Set.range y)
    (ht : T.Finite) (h : 2*width A ≤ T.ncard) :
    ∃ u, Exec T S y x (route A) u ∧ ∀ i, Cost (u i) (10*width A) := by
  obtain ⟨z,hz⟩ := fresh ht hx.1 h
  obtain ⟨ha,hb⟩ := return_space hx he hz
  have hv := (move_to y (hz.enlarge Set.diff_subset)).seq (move_to z ha)
  refine ⟨_,hv.finish hb,?_⟩
  rintro ⟨i,j⟩
  exact ((migrate_cost y z i).append (migrate_cost z x j)).mono (by omega)

theorem restore {F : Process A A} {g : ℕ} (h : Runtime F (fun _ => g))
    (hs : S.Finite) (hx : Good S x) (hh : g + 2*width A ≤ S.ncard) :
    ∃ t, Exec S S x x (F.seq (route A)) t ∧ ∀ o, Cost (t o) (g+10*width A) := by
  obtain ⟨T,y,t,he,hb⟩ := places h S hs (fun _ => by omega) x
  have hf (i : F.Outcome) : 2*width A ≤ (T i).ncard := by
    have hb' : S.ncard ≤ (T i).ncard + g := (hb i).room
    omega
  choose u hu hc using fun i => return_to hx (he.safe hx i).2 (hb i).finite (hf i)
  exact ⟨_,he.close (G := fun _ => route A) hu,fun o => (hb o.1).cost.append (hc _ o.2)⟩

theorem equal (F : Process A A) : (F.seq (route A)).DiamondLE F 0 := by
  apply Process.DiamondLE.of_eq
  intro X
  rw [Process.seq_act,(route_id A).act,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]

end LinearQFT.Hardware
