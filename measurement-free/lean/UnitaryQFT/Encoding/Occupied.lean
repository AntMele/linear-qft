import UnitaryQFT.Encoding.Toggle

/-! Each nonempty support determines a group whose nonzero encoder
outputs give independently adjustable rows in the next group. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
open scoped symmDiff

variable {R O : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype O] [DecidableEq O] {d : ℕ} {η : ℝ}

omit [DecidableEq O] in
theorem cyclic_load (h : Fintype.card O ≤ d * Fintype.card (Group R)) (S : Finset O) :
    S.card ≤ (S.image (cyclic R O)).card * (2*d) := by
  let r := Fintype.card R
  have hr : 0 < r := Fintype.card_pos
  have hb (x : O) : (Fintype.equivFin O x).val / r < 2*d := by
    refine (Nat.div_lt_iff_lt_mul hr).mpr ((Fintype.equivFin O x).isLt.trans_le ?_)
    simp only [Group,Fintype.card_prod,Fintype.card_bool] at h
    unfold r
    nlinarith
  let e (x : O) : R × Fin (2*d) := (cyclic R O x,⟨_,hb x⟩)
  have he : Function.Injective e := by
    intro x y heq
    have h₁ := congrArg (fun z : R × Fin (2*d) => (Fintype.equivFin R z.1).val) heq
    have h₂ := congrArg (fun z : R × Fin (2*d) => z.2.val) heq
    simp only [e,cyclic,Equiv.apply_symm_apply] at h₁ h₂
    apply (Fintype.equivFin O).injective
    apply Fin.ext
    have hx := Nat.mod_add_div (Fintype.equivFin O x).val r
    have hy := Nat.mod_add_div (Fintype.equivFin O y).val r
    unfold r at *
    rw [h₁,h₂] at hx
    exact hx.symm.trans hy
  have hh : S.image e ⊆ S.image (cyclic R O) ×ˢ (univ : Finset (Fin (2*d))) := by
    rintro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  simpa only [card_image_of_injective S he,card_product,card_univ,Fintype.card_fin] using
    card_le_card hh

def sendRow (i : Fin 3) (o : O) : ThreeRows O :=
  if i = 0 then .inl o else if i = 1 then .inr (.inl o) else .inr (.inr o)

def nextRow (i : Fin 3) (v : R) : Groups R := (i+1,true,v)

omit [Fintype R] [Fintype O] [DecidableEq R] [DecidableEq O] [Nonempty R] in
theorem next_inj (i : Fin 3) : Function.Injective (nextRow (R:=R) i) :=
  fun _ _ h => congrArg (fun x => x.2.2) h

omit [DecidableEq O] [DecidableEq R] in
theorem send_next (i : Fin 3) (o : O) :
    repeatNext (cyclic R O) (sendRow i o) = nextRow i (cyclic R O o) := by
  fin_cases i <;> rfl

omit [Fintype O] [DecidableEq O] [Nonempty R] in
theorem contribution (A : Matrix O (Group R) ℤ) (i : Fin 3) (o : O) :
    allGroups A (sendRow i o) = part A i o := by
  fin_cases i <;> rfl

omit [Fintype O] [DecidableEq O] [Nonempty R] in
theorem next_zero (A : Matrix O (Group R) ℤ) (i : Fin 3) (o : O) (v : R) :
    allGroups A (sendRow i o) (nextRow i v) = 0 := by
  rw [contribution]
  have hi : i + 1 ≠ i := by fin_cases i <;> decide
  simp [part,Matrix.mul_apply,Batch.padding,includeGroup,nextRow,Ne.symm hi]

end UnitaryQFT.Encoding
