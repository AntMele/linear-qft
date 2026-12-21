import Bridge.Gates

/-! Composition, spectators and wiring changes on the active register. -/
noncomputable section
namespace LinearQFT.Bridge
open Circuit Matrix QAlgorithms

variable {w : ℕ} {A B C D R : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype R] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [DecidableEq D] [DecidableEq R]

def pull (f : C → A) : Op C A := Matrix.of fun i j => if i = f j then 1 else 0

omit [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] in
theorem pulled (M : Op A B) (f : C → A) (b : B) (c : C) :
    (M * pull f) b c = M b (f c) := by
  simp [pull,Matrix.mul_apply,mul_ite]

variable [Reg A] [Reg B] [Reg C] [Reg D] [Reg R]

omit [Fintype B] [DecidableEq B] in
theorem enc_pull {x : Place w A} {y : Place w B} {f : B → A}
    (h : ∀ b, loc x (f b) = loc y b) : enc x * pull f = enc y := by
  ext i b
  rw [pulled]
  simp [enc,col,h]

omit [Fintype C] [DecidableEq C] [DecidableEq B] [DecidableEq D] [Reg A] [Reg C] in
theorem view_out (U : Op A B) (i : C ≃ A) (o : D ≃ B)
    {x : Place w (B × R)} {y : Place w (D × R)}
    (h : ∀ d r, loc x (o d,r) = loc y (d,r)) :
    enc x * onLeft U R * pull (fun p : C × R => (i p.1,p.2)) =
      enc y * onLeft (U.submatrix o i) R := by
  ext z ⟨c,r⟩
  rw [pulled,left_entry,left_entry,← o.sum_comp (fun b => enc x z (b,r) * U b (i c))]
  simp only [enc,col,of_apply,h,submatrix_apply]

def nest (x : Place w ((A × C) × R)) : Place w (A × (C × R)) :=
  (Equiv.sumAssoc (Pos A) (Pos C) (Pos R)).symm.toEmbedding.trans x

def unnest (x : Place w (A × (C × R))) : Place w ((A × C) × R) :=
  (Equiv.sumAssoc (Pos A) (Pos C) (Pos R)).toEmbedding.trans x

omit [Fintype A] [Fintype C] [Fintype R] [DecidableEq A] [DecidableEq C] [DecidableEq R] in
theorem loc_nest (x : Place w (A × (C × R))) (a : A) (c : C) (r : R) :
    loc x (a,c,r) = loc (unnest x) ((a,c),r) := by
  apply loc_eq
  · rintro ((j|j)|j) <;> exact loc_on x (a,c,r) _
  · intro j hj
    apply loc_off
    rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact hj ⟨.inl (.inl i),rfl⟩
    | inr i =>
      cases i with
      | inl i => exact hj ⟨.inl (.inr i),rfl⟩
      | inr i => exact hj ⟨.inr i,rfl⟩

theorem nest_in (x : Place w ((A × C) × R)) :
    enc (nest x) * pull (Equiv.prodAssoc A C R) = enc x := by
  apply enc_pull
  rintro ⟨⟨a,c⟩,r⟩
  have he : unnest (nest x) = x := by
    ext ((j|j)|j) <;> rfl
  exact (loc_nest (nest x) a c r).trans (by rw [he])

omit [Reg A] [DecidableEq B] in
theorem nest_out (U : Op A B) (x : Place w (B × (C × R))) :
    enc x * onLeft U (C × R) * pull (Equiv.prodAssoc A C R) =
      enc (unnest x) * onLeft (onLeft U C) R := by
  ext z ⟨⟨a,c⟩,r⟩
  rw [pulled]
  change (enc x * onLeft U (C × R)) z (a,c,r) = _
  rw [left_entry,left_entry,Fintype.sum_prod_type]
  simp [onLeft_apply,enc,col,loc_nest]

omit [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R] in
/-- Add a fresh zero register before the spectator. -/
theorem fresh (x : Place w (A × R)) (B : Type) [Reg B]
    (hw : width A + width B + width R ≤ w) :
    ∃ y : Place w ((A × B) × R), snd y = snd x ∧ ∀ a r,
      loc y ((a,zeros B),r) = loc x (a,r) := by
  obtain ⟨z,hz⟩ := enlarge x B (by rw [width_prod]; omega)
  let t := (Equiv.sumAssoc (Pos A) (Pos B) (Pos R)).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm (Pos B) (Pos R))).trans
      (Equiv.sumAssoc (Pos A) (Pos R) (Pos B)).symm)
  let y : Place w ((A × B) × R) := t.toEmbedding.trans z
  refine ⟨y,?_,?_⟩
  · rw [← hz]; rfl
  · intro a r
    suffices loc y ((a,zeros B),r) = loc z ((a,r),zeros B) by rw [this,loc_zero,hz]
    symm
    apply loc_eq
    · rintro ((j|j)|j) <;> exact loc_on z ((a,r),zeros B) _
    · intro i hi
      apply loc_off
      rintro ⟨j,rfl⟩
      exact hi ⟨t.symm j,congrArg z (t.apply_symm_apply j)⟩

end LinearQFT.Bridge
