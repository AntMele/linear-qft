import UnitaryQFT.Encoding.Batch

/-! A coherent binary diagonal. Each bit of an input word is ANDed with
the specified selector bit using an exact Toffoli. Since both inputs are
copied to clean scratch bits, coincident source wires cause no problem. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X Y : Type} [Reg X] [Fintype X] [DecidableEq X]
  [Reg Y] [Fintype Y] [DecidableEq Y]

theorem projected_and {u v : X → Bool} (hu : Projection u) (hv : Projection v) :
    Reversible 3 (fun z : X × Bool => (z.1,z.2 ^^ (u z.1 && v z.1))) 25 2 := by
  have hc := (copy_subset (P := 3) (projPair hu hv) univ).left Bool
  have ht := ((toffoli (P := 3) le_rfl).right X).view (Wiring.assoc _ _ _)
  have hfull := (((hc.seq ht).seq hc).view (Wiring.swapLast _ _ _))
  refine (Reversible.clean (f := fun z : X × Bool => (z.1,z.2 ^^ (u z.1 && v z.1)))
    hfull ?_).mono ?_ ?_
  · rintro ⟨x,b⟩
    let a := xorSubset univ (zeros (Bool × Bool)) (u x,v x)
    change ((x,b ^^ (a.1 && a.2)), xorSubset univ a (u x,v x)) = _
    simp only [a,xorSubset_zero,xorSubset_again]
  · rw [card_univ, ← width, width_prod, width_bool]
  · rw [width_prod, width_bool]
    decide

theorem and_bit {f : X → Y} (j : Pos Y) {u v : X → Bool} (hu : Projection u)
    (hv : Projection v) (he : ∀ x, atBit (f x) j = (u x && v x)) :
    Reversible 3 (fun z : X × Y => (z.1,xorSubset {j} z.2 (f z.1))) 25 2 := by
  have hc := ((projected_and hu hv).left _).view
    (((Wiring.refl X).prod (Wiring.single j)).trans (Wiring.assoc _ _ _).symm)
  apply hc.change
  rintro ⟨x,y⟩
  change (x,(singleOut j).symm (atBit y j ^^ (u x && v x),(singleOut j y).2)) =
    (x,xorSubset {j} y (f x))
  congr 1
  apply (singleOut j).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · simp [he]
  · funext i; simp [i.property]

theorem and_subset {f : X → Y} (S : Finset (Pos Y))
    (h : ∀ j : Pos Y, ∃ u v : X → Bool, Projection u ∧ Projection v ∧
       ∀ x, atBit (f x) j = (u x && v x)) :
    Reversible 3 (fun z : X × Y => (z.1,xorSubset S z.2 (f z.1))) (S.card*25) 2 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty, zero_mul]
    apply (Reversible.skip.mono le_rfl (by decide : 0 ≤ 2)).change
    rintro ⟨x,y⟩
    exact Prod.ext rfl (bit_ext (fun i => by simp))
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj, Nat.succ_mul]
    obtain ⟨u,v,hu,hv,he⟩ := h j
    apply (ih.seq (and_bit j hu hv he)).change
    rintro ⟨x,y⟩
    refine Prod.ext rfl (bit_ext fun i => ?_)
    by_cases hi : i = j
    · subst i; simp [hj]
    · simp [hi]

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}

def mask (w : I → Bool) (x : V I s) : V I s := fun i => if w i then x i else 0

omit [Fintype X] [DecidableEq X] in
theorem eval_mask {w : X → I → Bool} {x : X → V I s}
    (hw : Projection w) (hx : Projection x) :
    Eval s (fun z => mask (w z) (x z)) (Fintype.card I+1) := by
  intro M _ _ _ p hp T _ _ _ F k h
  let f := fun y => mask (w (p y)) (x (p y))
  have hc : Reversible 3 (fun z : M × V I s => (z.1,xorSubset univ z.2 (f z.1)))
      (width (V I s)*25) 2 := by
    apply and_subset
    rintro ⟨i,j⟩
    have hu : Projection (fun y : I → Bool => y i) :=
      fun l => .inr ⟨(i,l),fun _ => rfl⟩
    have hv : Projection (fun y : V I s => atBit y (i,j)) :=
      fun _ => .inr ⟨(i,j),fun _ => rfl⟩
    refine ⟨_,_,hu.comp (hw.comp hp),hv.comp (hx.comp hp),?_⟩
    intro y
    cases hw' : w (p y) i <;> simp [f,mask,hw']
  have hmid := h (M × V I s) Prod.fst Prod.snd Projection.fst Projection.snd
  have hfull := ((((hc.left T).seq hmid).seq (hc.left T)).view (Wiring.swapLast _ _ _))
  refine (Reversible.clean (f := useOn (fun x => F x (f x))) hfull ?_).mono ?_ ?_
  · rintro ⟨y,t⟩
    let a := xorSubset univ (zeros (V I s)) (f y)
    change ((y,F y a t),xorSubset univ a (f y)) = _
    simp only [a,xorSubset_zero,xorSubset_again,useOn]
  · simp only [width_array,width_word,addBudget]
    nlinarith
  · simp only [width_array,width_word,addBudget]
    nlinarith [max_le_add_of_nonneg (by omega : 0 ≤ 2) (by omega : 0 ≤ k),
      max_le_add_of_nonneg (by omega : 0 ≤ max 2 k) (by omega : 0 ≤ 2)]

end UnitaryQFT.Encoding
