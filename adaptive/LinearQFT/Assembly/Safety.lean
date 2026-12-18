import LinearQFT.Assembly.Exec

/-! No pulse can access an unallocated wire. The output positions
are distinct, and the total set of qubit positions is invariant. -/

namespace LinearQFT.Assembly
open Circuit

variable {A B : Type} [Reg A] [Reg B] {S T : Set Wire} {x : Frame A} {y : Frame B}

theorem Good.join (hx : Good (S ∪ Set.range y) x) (hy : Good S y) :
    Good S (pair x y) :=
  ⟨frame_pair hx.1 hy.1 (fun i j he => hx.2 i (.inr ⟨j,he.symm⟩)),by
    rintro (i|j)
    · exact fun h => hx.2 i (.inl h)
    · exact hy.2 _⟩

theorem Good.release (h : Good S (pair x y)) : Good (S ∪ Set.range y) x :=
  ⟨h.left.1,by
    rintro i (hi|⟨j,hj⟩)
    · exact h.left.2 i hi
    · exact h.separate i j hj.symm⟩

theorem Good.both (hx : Good S x) (hy : Good S y) (hd : ∀ i j, x i ≠ y j) :
    Good S (pair x y) := by
  refine ⟨frame_pair hx.1 hy.1 hd,?_⟩
  rintro (i|j)
  · exact hx.2 i
  · exact hy.2 j

theorem Good.spectator {C : Type} [Reg C] {z : Frame C} (h : Good S (pair x z))
    (hy : Good T y) (he : S ∪ Set.range x = T ∪ Set.range y) : Good T (pair y z) := by
  have hz : Good (T ∪ Set.range y) z := he ▸ (h.view (View.comm x z)).release
  exact (hz.join hy).view (View.comm _ _)

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {F : Process A B}
  {t : F.Outcome → Tape}

theorem Exec.safe (h : Exec S T x y F t) (hx : Good S x) :
    Good T y ∧ S ∪ Set.range x = T ∪ Set.range y ∧ ∀ o, Fits (S ∪ Set.range x) (t o) := by
  induction h with
  | coherent h => exact ⟨hx,rfl,fun _ => (h.fits hx).mono (by rw [Set.union_comm])⟩
  | reset hy _ =>
    refine ⟨hx.join hy,by rw [pair_range]; ext; simp; tauto,?_⟩
    intro _ g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact .inl (.inr ⟨i,rfl⟩)
  | read h =>
    refine ⟨hx.release,by rw [pair_range]; ext; simp; tauto,?_⟩
    intro o
    rw [pair_range]
    exact (h.fits o).mono (fun _ hw => .inr (.inr hw))
  | bind h _ ih ik =>
    obtain ⟨hy,he,hf⟩ := ih hx
    obtain ⟨o⟩ := h.outcomes
    have hh := ik o hy
    refine ⟨hh.1,he.trans hh.2.1,?_⟩
    rintro ⟨i,j⟩
    exact (fits_append ..).mpr ⟨hf i,by rw [he]; exact (ik i hy).2.2 j⟩
  | coins hl _ ih =>
    have hh := ih (Classical.arbitrary _) hx
    refine ⟨hh.1,hh.2.1,?_⟩
    rintro ⟨i,j⟩
    refine (fits_append ..).mpr ⟨?_,(ih i hx).2.2 j⟩
    intro g hg
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
    trivial
  | left _ _ ih =>
    obtain ⟨hy,he,hf⟩ := ih hx.left
    refine ⟨hx.spectator hy he,?_,?_⟩
    · rw [pair_range,pair_range,← Set.union_assoc,← Set.union_assoc,he]
    · intro o
      rw [pair_range,← Set.union_assoc]
      exact (hf o).mono (fun _ hw => .inl hw)
  | view _ ho hi ih =>
    obtain ⟨hy,he,hf⟩ := ih (hx.view hi)
    refine ⟨hy.view ho.symm,?_,?_⟩
    · rw [ho.same,hi.same,he]
    · rw [hi.same]; exact hf
  | rename _ e _ ih =>
    obtain ⟨hy,he,hf⟩ := ih hx
    exact ⟨hy,he,fun o => hf (e o)⟩

end LinearQFT.Assembly
