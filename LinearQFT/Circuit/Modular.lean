import LinearQFT.Circuit.Projection

/-! Known shifts, additions from padded or shifted wires, and phase gradients. -/

noncomputable section
namespace LinearQFT.Circuit
open Resource Finset Matrix

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {p P : ℕ}

theorem projected_copy {f : A → Word p} (h : Projection f) :
    Reversible P (fun z : A × Word p => (z.1,xorSubset univ z.2 (f z.1))) p 0 := by
  simpa only [card_univ, show Fintype.card (Pos (Word p)) = p from width_word p] using copy_subset (P := P) h univ

theorem projected_add (hp : 3 ≤ P) {f : A → Word p} (h : Projection f) :
    Reversible P (fun z : A × Word p => (z.1,z.2+f z.1)) (45*p+1) (p+1) := by
  have hc := ((projected_copy (P := P) h).left (Word p)).view (Wiring.swapLast _ _ _)
  have ha := (((add_cost hp p).view (Wiring.comm _ _)).right A).view (Wiring.assoc _ _ _)
  have hfull := (hc.seq ha).seq hc
  change Reversible P (fun z : (A × Word p) × Word p =>
    ((z.1.1,z.1.2 + xorSubset univ z.2 (f z.1.1)),
      xorSubset univ (xorSubset univ z.2 (f z.1.1)) (f z.1.1))) (p+(42*p+1)+p) 1 at hfull
  refine (Reversible.clean (f := fun z : A × Word p => (z.1,z.2+f z.1)) hfull
    (fun z => by simp only [xorSubset_zero, xorSubset_again])).mono ?_ ?_ <;>
    rw [width_word] <;> omega

theorem add_constant (hp : 3 ≤ P) (t : Word p) :
    Reversible P (fun z : Word p => z+t) (45*p+1) (p+1) := by
  have hc := projected_copy (P := P) (A := Word p) (Projection.const t)
  have ha := (add_cost hp p).view (Wiring.comm _ _)
  have hfull := (hc.seq ha).seq hc
  change Reversible P (fun z : Pair p =>
    (z.1 + xorSubset univ z.2 t, xorSubset univ (xorSubset univ z.2 t) t))
    (p+(42*p+1)+p) 1 at hfull
  refine (Reversible.clean (f := fun z => z+t) hfull
    (fun z => by simp only [xorSubset_zero, xorSubset_again])).mono ?_ ?_ <;>
    rw [width_word] <;> omega

theorem shift_cost (hp : 3 ≤ P) (t : Word p) : Gates P (shift t) (45*p+1) (p+1) :=
  add_constant hp t

theorem phase_bit {f : A → Word p} (h : Projection f) (hz : f (zeros A) = 0)
    (j : Fin p) (t : Word p) (hp : p ≤ P) :
    Phase P (fun x => if bit (f x) j then χ t else 1) 1 0 := by
  rcases h j with ⟨c,hc⟩|⟨i,hi⟩
  · have hh := hc (zeros A)
    rw [hz, at_word, bit_zero] at hh
    subst c
    apply (Phase.one.mono (by decide : 0 ≤ 1) le_rfl).change
    intro x; rw [show bit (f x) j = false from hc x]; rfl
  · apply (Phase.wire i t hp).change
    intro x
    rw [show bit (f x) j = _ from hi x]

theorem projected_phase {f : A → Word p} (h : Projection f) (hz : f (zeros A) = 0)
    (t : Word p) (hp : p ≤ P) : Phase P (fun x => χ (t * f x)) p 0 := by
  have he := Phase.prod univ
    (fun i : Fin p => fun x => if bit (f x) i then χ (t * 2^i.val) else 1)
    (fun i _ => phase_bit h hz i _ hp)
  rw [card_univ, Fintype.card_fin, mul_one] at he
  apply he.change
  intro x
  simpa only [ZMod.natCast_zmod_val] using (gradient t (f x)).symm

theorem clock_cost (t : Word p) (hp : p ≤ P) : Gates P (clock t) p 0 :=
  (projected_phase (Projection.self _) (zeros_word p) t hp).gate

theorem correct_cost (h3 : 3 ≤ P) (hp : p ≤ P) (l : Label p) :
    Gates P (correct l) (46*p+1) (p+1) :=
  (((shift_cost h3 (-l.2)).mul (clock_cost (-l.1) hp)).right _).mono (by omega) (by omega)

theorem twirl_cost (h3 : 3 ≤ P) (hp : p ≤ P) (z : Pair p) :
    Gates P (randomize z) (92*p+2) (p+1) := by
  apply ((clock_cost z.2 hp).left _ |>.mul (((shift_cost h3 z.2).right _).mul
    (((shift_cost h3 z.1).left _).mul ((clock_cost z.1 hp).right _)))).mono <;> omega

end LinearQFT.Circuit
