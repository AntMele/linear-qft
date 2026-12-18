import LinearQFT.Bounds.Touches

/-! A physical wire absent from the instruction list preserves its
computational basis value on every nonzero matrix entry. -/

namespace LinearQFT.Physical
open Assembly Circuit Matrix

variable {A B C D : Type} [Reg A] [Reg B] [Reg C] [Reg D]
  {x : Frame A} {y : Frame B} {z : Frame C} {v : Frame D} {t u : Tape}
  {U : Op A B} {V : Op B C}

namespace Preserved

theorem all (ht : ∀ i, x i ∈ touches t) : Preserved x y U t := by
  rintro _ hw _ _ _ _ ⟨i,rfl,_⟩
  exact False.elim (hw (ht i))

theorem seq [Fintype B] (hu : Preserved x y U t) (hv : Preserved y z V u) :
    Preserved x z (V * U) (t ++ u) := by
  intro w hw c a h b hb
  rw [touches_append,List.mem_append,not_or] at hw
  rw [Matrix.mul_apply] at h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hc,ha⟩ := mul_ne_zero_iff.mp hj
  exact hv _ hw.2 _ _ hc _ (hu _ hw.1 _ _ ha _ hb)

theorem left [DecidableEq C] (hu : Preserved x y U t) (z : Frame C) :
    Preserved (pair x z) (pair y z) (onLeft U C) t := by
  rintro w hw ⟨b,j⟩ ⟨a,i⟩ h r hr
  rw [onLeft_apply] at h
  by_cases he : j = i
  · subst j
    rw [if_pos rfl] at h
    rw [Here.pair_iff] at hr ⊢
    exact hr.imp_left (hu _ hw _ _ h _)
  · exact False.elim (h (if_neg he))

theorem view {e : D ≃ B} {f : C ≃ A} (hu : Preserved x y U t)
    (ho : View e v y) (hi : View f z x) :
    Preserved z v (U.submatrix e f) t := by
  intro w hw b a h r hr
  exact (Here.view ho b).mp (hu _ hw _ _ h _ ((Here.view hi a).mpr hr))

theorem reset [DecidableEq A] [DecidableEq B] (l : List (Pos B)) :
    Preserved x (pair x y) (zeroIn A B) (clear y l) := by
  rintro _ _ ⟨b,z⟩ a h r hr
  rw [zero_move,move,of_apply] at h
  have he : (b,z) = (a,zeros B) := by by_contra ht; exact h (if_neg ht)
  rw [he,Here.pair_iff]
  exact .inl hr

theorem read [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {V : Sq B} {f : B → Tape} (h : Scans y V f) (j : B) :
    Preserved (pair x y) x ((measureRight A V).K j) (f j) := by
  rintro w hw a ⟨b,i⟩ he r hr
  change ((readRight A B).K j * onRight A V) a (b,i) ≠ 0 at he
  rw [readRight_mul,onRight_apply] at he
  have hab : a = b := by by_contra ht; exact he (if_neg ht)
  subst a
  exact (Here.pair_iff _ _ |>.mp hr).resolve_right (by
    rintro ⟨k,rfl,_⟩; exact hw (read_touches h j k))

theorem clean [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {U : Sq A} {V : Sq (A × B)} {l : List (Pos B)}
    (hl : Lists l) (hv : Preserved (pair x y) (pair x y) V t)
    (hr : V * zeroIn A B = zeroIn A B * U) :
    Preserved x x U (clear y l ++ t) := by
  intro w hw b a h r ha
  rw [touches_append,List.mem_append,not_or] at hw
  have he : V (b,zeros B) (a,zeros B) = U b a := by
    have hh := congrArg (fun M => M (b,zeros B) a) hr
    rw [zero_move] at hh
    dsimp only at hh
    rw [move_col] at hh
    simpa [Matrix.mul_apply,move,ite_mul] using hh
  have hu := hv _ hw.2 _ _ (he.symm ▸ h : V (b,zeros B) (a,zeros B) ≠ 0) r
    ((Here.pair_iff _ _).mpr (.inl ha))
  exact ((Here.pair_iff _ _).mp hu).resolve_right (by
    rintro ⟨i,rfl,_⟩; exact hw.1 (reset_touches hl _ i))

end Preserved
end LinearQFT.Physical
