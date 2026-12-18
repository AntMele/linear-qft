import LinearQFT.Assembly.Pulse

/-!
The live frame is injective and avoids the available scratch set.
Temporary registers are allocated only from this set.
-/

namespace LinearQFT.Assembly
open Circuit

variable {A B C I : Type} [Reg A] [Reg B] [Reg C]
  {x : Frame A} {y : Frame B} {S T : Set Wire} {e : A ≃ B}

theorem pair_range (x : Frame A) (y : Frame B) :
    Set.range (pair x y) = Set.range x ∪ Set.range y := by
  ext w
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨j,rfl⟩
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr j,rfl⟩

theorem View.same (h : View e x y) : Set.range x = Set.range y := by
  obtain ⟨r,hr⟩ := h.positions
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨r.symm i,by simpa using (hr (r.symm i)).1⟩
  · rintro ⟨i,rfl⟩
    exact ⟨r i,(hr i).1.symm⟩

theorem Good.view (hx : Good S x) (h : View e x y) : Good S y := by
  obtain ⟨r,hr⟩ := h.positions
  constructor
  · intro i j hij
    exact r.injective (hx.1 (((hr i).1.symm.trans hij).trans (hr j).1))
  · intro j
    rw [(hr j).1]
    exact hx.2 _

theorem Good.shrink (hx : Good S x) (ht : T ⊆ S) : Good T x :=
  ⟨hx.1,fun i hh => hx.2 i (ht hh)⟩

theorem Good.left (hx : Good S (pair x y)) : Good S x :=
  ⟨fun _ _ h => Sum.inl.inj (hx.1 (a₁ := .inl _) (a₂ := .inl _) h),fun i => hx.2 (.inl i)⟩

theorem Good.right (hx : Good S (pair x y)) : Good S y := (hx.view (View.comm x y)).left

theorem Good.separate (hx : Good S (pair x y)) (i : Pos A) (j : Pos B) : x i ≠ y j :=
  fun h => Sum.inl_ne_inr (hx.1 (a₁ := .inl i) (a₂ := .inr j) h)

def Owned (S : Set Wire) (x : Frame A) := Function.Injective x ∧ Set.range x ⊆ S

theorem Owned.mem (h : Owned S x) (i : Pos A) : x i ∈ S := h.2 ⟨i,rfl⟩

theorem Good.reserve (hx : Good S x) (hy : Owned S y) :
    Good (S \ Set.range y) (pair x y) := by
  constructor
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hx.1 he)
    · exact False.elim (hx.2 i (by rw [show x i = y j from he]; exact hy.mem j))
    · exact False.elim (hx.2 j (by rw [← show y i = x j from he]; exact hy.mem i))
    · exact congrArg Sum.inr (hy.1 he)
  · rintro (i|j) hh
    · exact hx.2 i hh.1
    · exact hh.2 ⟨j,rfl⟩

theorem Owned.enlarge (h : Owned S x) (ht : S ⊆ T) : Owned T x :=
  ⟨h.1,h.2.trans ht⟩

theorem Owned.card [Fintype S] (h : Owned S x) : width A ≤ Fintype.card S :=
  Fintype.card_le_of_injective (fun i : Pos A => (⟨x i,h.mem i⟩ : S))
    (fun _ _ he => h.1 (congrArg Subtype.val he))

theorem word_injective (w : Span) (p : ℕ) : Function.Injective (word w p) := by
  intro i j he
  change Fin p at i j
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Wire.bit he)

theorem frame_pair {x : Frame A} {y : Frame B} (hx : Function.Injective x)
    (hy : Function.Injective y) (h : ∀ i j, x i ≠ y j) : Function.Injective (pair x y) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (hx he)
  · exact False.elim (h i j he)
  · exact False.elim (h j i he.symm)
  · exact congrArg Sum.inr (hy he)

end LinearQFT.Assembly
