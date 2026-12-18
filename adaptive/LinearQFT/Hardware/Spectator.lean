import LinearQFT.Hardware.Branch

/-! Propagate a spectator and a change of wire names through the same adaptive paths. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

namespace Paths
variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Set Wire} {x : Frame A} {F : Process A B} {T : F.Outcome → Set Wire}
  {y : F.Outcome → Frame B} {t : F.Outcome → Tape}

theorem left (h : Paths S x F T y t) (z : Frame C) :
    Paths S (pair x z) (F.withRef C) T (fun i => pair (y i) z) t := by
  induction h with
  | fixed h => exact .fixed (h.left z)
  | @bind A B E _ _ _ _ _ _ _ _ _ S x F G T y t R w u _ _ ih ih' =>
    have he := ih.bind (F := F.withRef C) (G := fun i => (G i).withRef C) (R := R)
      (z := fun i j => pair (w i j) z) (u := u) ih'
    refine he.rename (G := (F.bind G).withRef C) (Equiv.refl _) ?_
    rintro ⟨i,j⟩
    change onLeft ((G i).K j * F.K i) C = onLeft ((G i).K j) C * onLeft (F.K i) C
    simpa only [one_mul] using Matrix.mul_kronecker_mul ((G i).K j) (F.K i)
      (1 : Sq C) (1 : Sq C)
  | @rename A B _ _ _ _ _ _ S x F G _ _ _ _ e hk ih =>
    refine ih.rename (G := G.withRef C) e ?_
    intro i
    change onLeft (G.K i) C = _
    rw [hk]; rfl

theorem view (h : Paths S x F T y t) {inp : C ≃ A} {out : D ≃ B}
    {v : Frame C} {w : F.Outcome → Frame D} (hi : View inp v x)
    (ho : ∀ i, View out (w i) (y i)) :
    Paths S v (F.coords out inp) T w t := by
  induction h generalizing C D with
  | @fixed A B _ _ _ _ _ _ S T x y F t he =>
    obtain ⟨j⟩ := he.outcomes
    have hh : w = fun _ => w j := by
      funext i
      obtain ⟨r,hr⟩ := (ho j).positions
      funext k
      obtain ⟨p,rfl⟩ := r.surjective k
      obtain ⟨q,hq,hb⟩ := ho i p
      have heq : r p = q := by
        let bits := fun b : Pos D => decide (r p = b)
        obtain ⟨a,ha⟩ := (Reg.enc (A := D)).surjective bits
        have hn := ((hr p).2 a).symm.trans (hb a)
        unfold atBit at hn
        simpa [ha,bits] using hn.symm
      rw [heq,← hq,← heq,(hr p).1]
    rw [hh]
    exact .fixed (he.view (ho j) hi)
  | @bind A B E _ _ _ _ _ _ _ _ _ S x F G T y t R z u _ _ ih ih' =>
    have ha := ih hi (fun i => View.refl (y i))
    have hb := ha.bind (F := F.coords (Equiv.refl B) inp) (G := fun i => (G i).coords out (Equiv.refl B))
      (R := R) (z := fun i j => w ⟨i,j⟩) (u := u)
      (fun i => ih' i (View.refl _) (fun j => ho ⟨i,j⟩))
    refine hb.rename (G := (F.bind G).coords out inp) (Equiv.refl _) ?_
    rintro ⟨i,j⟩
    ext a b
    rfl
  | @rename A B _ _ _ _ _ _ S x F G T y t _ e hk ih =>
    have ha := ih hi (w := fun i => w (e.symm i)) (out := out)
      (fun i => by simpa only [e.apply_symm_apply] using ho (e.symm i))
    have hh : ∀ i, (G.coords out inp).K i = (F.coords out inp).K (e i) := by
      intro i
      change (G.K i).submatrix out inp = _
      rw [hk]; rfl
    have he := ha.rename (G := G.coords out inp) e hh
    have hw : (fun i : G.Outcome => w (e.symm (e i))) = w := by
      funext i; rw [e.symm_apply_apply]
    rw [← hw]
    exact he

end Paths

end LinearQFT.Hardware
