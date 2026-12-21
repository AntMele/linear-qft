import UnitaryQFT.Product.PortProbability

/-! Round the inputs of a binary port table. The grid for sparse
receiver inputs has logarithmic size proportional to the support bound. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Port
open Finset
open scoped Classical
variable {M K L : ℕ} [NeZero M] {C : Type} [Fintype C]

def thin {A : Type} [Zero A] [DecidableEq A] (t : C → A) := (univ.filter fun c => t c ≠ 0).card

theorem thin_count (L K : ℕ) [NeZero K] (C : Type) [Fintype C] :
    (univ.filter fun t : C → Fin K => thin t ≤ L).card ≤ (1+Fintype.card C*K)^L := by
  induction L with
  | zero =>
    rw [pow_zero]
    have he (t : C → Fin K) (h : thin t ≤ 0) : t = 0 := by
      funext i
      by_contra hn
      have hh := Finset.card_pos.mpr (⟨i,mem_filter.mpr ⟨mem_univ i,hn⟩⟩ :
        (univ.filter fun c => t c ≠ 0).Nonempty)
      exact (not_lt_of_ge h) hh
    exact card_le_one.mpr (fun x hx y hy => (he x (mem_filter.mp hx).2).trans
      (he y (mem_filter.mp hy).2).symm)
  | succ L ih =>
    let S := univ.filter fun t : C → Fin K => thin t ≤ L
    let f : Option (C × Fin K) × (C → Fin K) → C → Fin K :=
      fun z => z.1.elim z.2 (fun p => Function.update z.2 p.1 p.2)
    have h : (univ.filter fun t : C → Fin K => thin t ≤ L+1) ⊆ (univ ×ˢ S).image f := by
      intro t ht
      by_cases hh : thin t ≤ L
      · exact mem_image.mpr ⟨(none,t),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
          ⟨mem_univ _,hh⟩⟩,rfl⟩
      have hu := (mem_filter.mp ht).2
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun c => t c ≠ 0).card from
        Nat.lt_of_le_of_lt (Nat.zero_le L) (lt_of_not_ge hh))
      have he : thin (Function.update t i 0) ≤ L := by
        have hsub : (univ.filter fun c => Function.update t i 0 c ≠ 0) ⊆
            (univ.filter fun c => t c ≠ 0).erase i := by
          intro c hc
          by_cases hci : c = i
          · simp [hci] at hc
          · simpa [hci] using hc
        apply (card_le_card hsub).trans
        rw [card_erase_of_mem hi]
        unfold thin at hu
        omega
      exact mem_image.mpr ⟨(some (i,t i),Function.update t i 0),
        mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩,by simp [f]⟩
    apply (card_le_card h).trans (card_image_le.trans ?_)
    rw [card_product,card_univ,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
      add_comm _ 1,pow_succ']
    exact Nat.mul_le_mul_left _ ih

def cell (K : ℕ) [NeZero K] (x : ZMod M) : Fin K :=
  ⟨K*x.val/M,(Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos _))⟩

theorem close [NeZero K] (x y : ZMod M) (h : cell K x = cell K y) :
    K*mag (x-y) < M := by
  have ha := congrArg Fin.val h
  change K*x.val/M = K*y.val/M at ha
  have hh (u v : ZMod M) (e : K*u.val/M = K*v.val/M) (hv : v.val ≤ u.val) :
      K*mag (u-v) < M := by
    have hu := Nat.mod_add_div (K*u.val) M
    have hv' := Nat.mod_add_div (K*v.val) M
    rw [e] at hu
    have hm := Nat.mod_lt (K*u.val) (NeZero.pos M)
    unfold mag
    rw [ZMod.valMinAbs_natAbs_eq_min]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left K (min_le_left _ _))
    rw [ZMod.val_sub hv,Nat.mul_sub]
    omega
  rcases le_total x.val y.val with e|e
  · rw [← mag_neg,neg_sub]
    exact hh _ _ ha.symm e
  · exact hh _ _ ha e

def mesh (C : Type) [Fintype C] := 65536*(Fintype.card C + 1)
instance (C : Type) [Fintype C] : NeZero (mesh C) := ⟨by unfold mesh; omega⟩

theorem project_close (t u : C → ZMod M)
    (h : cell (mesh C) ∘ t = cell (mesh C) ∘ u) (b : C → Bool) :
    65536*mag (project t b - project u b) < M := by
  let f (c : C) := (if b c then t c else 0) - (if b c then u c else 0)
  have he (c : C) : mesh C * mag (f c) ≤ M := by
    by_cases hc : b c
    · simpa [f,hc] using (close (t c) (u c) (congrFun h c)).le
    · simp [f,hc]
  have hg : mesh C * mag (project t b - project u b) ≤ Fintype.card C * M := by
    rw [project,project,← sum_sub_distrib]
    apply (Nat.mul_le_mul_left _ (mag_sum _ _)).trans
    rw [Finset.mul_sum]
    simpa using sum_le_card_nsmul univ _ _ (fun c _ => he c)
  unfold mesh at hg
  have hm := NeZero.pos M
  by_contra! hh
  nlinarith [Nat.mul_le_mul_left (Fintype.card C+1) hh]

end UnitaryQFT.Product.Cyclic.Port
