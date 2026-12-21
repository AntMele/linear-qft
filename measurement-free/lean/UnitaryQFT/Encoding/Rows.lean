import UnitaryQFT.Encoding.Occupied

/-! The pivot criterion for the actual skew matrix in Appendix J. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {R O : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype O] [DecidableEq O] {d : ℕ} {η : ℝ}

def firstGroup (S : Finset (Groups R)) : Fin 3 :=
  if ∃ v, (0,v) ∈ S then 0 else if ∃ v, (1,v) ∈ S then 1 else 2

omit [Nonempty R] in
theorem first_occupied {S : Finset (Groups R)} (hs : S ≠ ∅) :
    ∃ v, (firstGroup S,v) ∈ S := by
  unfold firstGroup
  split_ifs with h₀ h₁
  · exact h₀
  · exact h₁
  · obtain ⟨⟨i,v⟩,hv⟩ := nonempty_iff_ne_empty.mpr hs
    fin_cases i
    · exact (h₀ ⟨v,hv⟩).elim
    · exact (h₁ ⟨v,hv⟩).elim
    · exact ⟨v,hv⟩

def hits (A : Matrix O (Group R) ℤ) (S : Finset (Groups R)) :=
  supp 1 (A *ᵥ fun v => plane 0 S (firstGroup S,v))

def occupied (A : Matrix O (Group R) ℤ) (S : Finset (Groups R)) : Finset (Groups R) :=
  ((hits A S).image (cyclic R O)).image (nextRow (firstGroup S))

omit [DecidableEq O] in
theorem occupied_size {A : Matrix O (Group R) ℤ} (ha : Distance η A)
    (hl : Fintype.card O ≤ d * Fintype.card (Group R))
    {S : Finset (Groups R)} (hs : S ≠ ∅) :
    η * Fintype.card (Group R) ≤ ((occupied A S).card * (2*d) : ℕ) := by
  have hp : 0 < wt (fun v => plane 0 S (firstGroup S,v)) := by
    obtain ⟨v,hv⟩ := first_occupied hs
    exact card_pos.mpr ⟨v,by simp [plane,hv]⟩
  refine (ha _ hp).trans ?_
  unfold occupied
  rw [card_image_of_injective _ (next_inj _)]
  exact_mod_cast cyclic_load hl (hits A S)

omit [DecidableEq O] in
theorem occupied_lower (A : Matrix O (Group R) ℤ) (S : Finset (Groups R)) :
    ∀ j ∈ occupied A S, j.2.1 = true := by
  intro j hj
  obtain ⟨v,_,rfl⟩ := mem_image.mp hj
  rfl

theorem occupied_toggle (A : Matrix O (Group R) ℤ) (S : Finset (Groups R)) :
    Toggle (occupied A S) (marked (allGroups A) (repeatRows (repeatNext (cyclic R O)))
      (occupied A) S) := by
  apply toggle_skew
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  obtain ⟨o,ho,rfl⟩ := mem_image.mp hv
  refine ⟨sendRow (firstGroup S) o,send_next _ _,?_,?_⟩
  · have he : (allGroups A *ᵥ plane 0 S) (sendRow (firstGroup S) o) =
        (part A (firstGroup S) *ᵥ plane 0 S) o := by
      simp only [mulVec,contribution]
    rw [he,part_apply]
    simpa [hits] using ho
  · intro j hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    exact next_zero _ _ _ _

end UnitaryQFT.Encoding
