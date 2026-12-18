import LinearQFT.Assembly.Readout

/-!
Physical semantics for adaptive traces. The first two indices record
the free positions before and after the operation. Allocating a register
removes its positions from this pool. Measuring it returns them. The
continuation of a bind has access only to earlier outcomes.
-/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Matrix

inductive Exec :
    {A B : Type} → [Reg A] → [Fintype A] → [DecidableEq A] →
    [Reg B] → [Fintype B] → [DecidableEq B] →
    Set Wire → Set Wire → Frame A → Frame B → (F : Process A B) → (F.Outcome → Tape) → Prop
  | coherent {A : Type} [Reg A] [Fintype A] [DecidableEq A] {S} {x : Frame A} {U : Sq A} {t}
      (h : Emit S x U t) : Exec S S x x (Process.single U) (fun _ => t)
  | reset {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {S} {x : Frame A} {y : Frame B} {l : List (Pos B)} (hy : Good S y) (hl : Lists l) :
      Exec (S ∪ Set.range y) S x (pair x y) (Process.single (zeroIn A B)) (fun _ => clear y l)
  | read {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {S} {x : Frame A} {y : Frame B} {V : Sq B} {t} (h : Scans y V t) :
      Exec S (S ∪ Set.range y) (pair x y) x (measureRight A V) t
  | bind {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg C] [Fintype C] [DecidableEq C] {S T R} {x : Frame A} {y : Frame B} {z : Frame C}
      {F : Process A B} {G : F.Outcome → Process B C} {t} {u : ∀ i, (G i).Outcome → Tape}
      (hf : Exec S T x y F t) (hg : ∀ o, Exec T R y z (G o) (u o)) :
      Exec S R x z (F.bind G) (fun o => t o.1 ++ u o.1 o.2)
  | coins {A B I : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg I] [Fintype I] [Nonempty I] {S T} {x : Frame A} {y : Frame B} {l : List (Pos I)}
      {F : I → Process A B} {t : ∀ i, (F i).Outcome → Tape} (hl : Lists l)
      (hf : ∀ i, Exec S T x y (F i) (t i)) :
      Exec S T x y (Process.mix (Law.uniform I) F) (fun o => toss l o.1 ++ t o.1 o.2)
  | left {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg C] [Fintype C] [DecidableEq C] {S T} {x : Frame A} {y : Frame B}
      {F : Process A B} {t} (h : Exec S T x y F t) (z : Frame C) :
      Exec S T (pair x z) (pair y z) (F.withRef C) t
  | view {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
      {S T} {x : Frame A} {y : Frame B} {z : Frame C} {w : Frame D} {F : Process A B} {t}
      (h : Exec S T x y F t) {out : D ≃ B} {inp : C ≃ A} (ho : View out w y) (hi : View inp z x) :
      Exec S T z w (F.coords out inp) t
  | rename {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {S T} {x : Frame A} {y : Frame B} {F G : Process A B} {t}
      (h : Exec S T x y F t) (e : G.Outcome ≃ F.Outcome) (hk : ∀ i, G.K i = F.K (e i)) :
      Exec S T x y G (fun i => t (e i))

namespace Exec
variable {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] {S T R : Set Wire} {x : Frame A} {y : Frame B}
  {F : Process A B} {t u : F.Outcome → Tape}

theorem right (h : Exec S T x y F t) (z : Frame C) :
    Exec S T (pair z x) (pair z y) (F.afterLeft C) t :=
  (h.left z).view (View.comm _ _) (View.comm _ _)

theorem tape (h : Exec S T x y F t) (he : ∀ o, t o = u o) : Exec S T x y F u :=
  (funext he : t = u) ▸ h

theorem start (h : Exec S T x y F t) (he : S = R) : Exec R T x y F t := by subst R; exact h

theorem finish (h : Exec S T x y F t) (he : T = R) : Exec S R x y F t := by subst R; exact h

theorem tp (h : Exec S T x y F t) : F.TP := by
  induction h with
  | coherent h => exact Process.TP.single h.iso
  | reset => exact Process.TP.single zeroIn_iso
  | read h =>
    obtain ⟨_,_,R,_⟩ := h
    exact read_tp R
  | bind _ _ h k => exact h.bind k
  | coins _ _ ih => exact Process.TP.mix _ ih
  | left _ _ ih => exact ih.withRef _
  | view _ _ _ ih => exact ih.coords _ _
  | rename _ e hk ih =>
    intro x
    simp only [hk]
    exact (e.sum_comp _).trans (ih x)

theorem outcomes (h : Exec S T x y F t) : Nonempty F.Outcome := by
  by_contra hn
  haveI : IsEmpty F.Outcome := not_nonempty_iff.mp hn
  have hh := h.tp (basis (zeros A))
  simp at hh

end Exec
end LinearQFT.Assembly
