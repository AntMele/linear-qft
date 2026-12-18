import LinearQFT.Hardware.Coherent

/-! During a computation the occupied positions can depend on the classical record. Each leaf has its own output frame and free set. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

inductive Paths :
    {A B : Type} → [Reg A] → [Fintype A] → [DecidableEq A] →
    [Reg B] → [Fintype B] → [DecidableEq B] →
    Set Wire → Frame A → (F : Process A B) → (F.Outcome → Set Wire) →
      (F.Outcome → Frame B) → (F.Outcome → Tape) → Prop
  | fixed {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {S T} {x : Frame A} {y : Frame B} {F : Process A B} {t}
      (h : Exec S T x y F t) : Paths S x F (fun _ => T) (fun _ => y) t
  | bind {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg C] [Fintype C] [DecidableEq C] {S} {x : Frame A} {F : Process A B}
      {G : F.Outcome → Process B C} {T y t}
      {R : ∀ i, (G i).Outcome → Set Wire} {z : ∀ i, (G i).Outcome → Frame C}
      {u : ∀ i, (G i).Outcome → Tape} (h : Paths S x F T y t)
      (k : ∀ i, Paths (T i) (y i) (G i) (R i) (z i) (u i)) :
      Paths S x (F.bind G) (fun o => R o.1 o.2) (fun o => z o.1 o.2)
        (fun o => t o.1 ++ u o.1 o.2)
  | rename {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {S} {x : Frame A} {F G : Process A B} {T y t}
      (h : Paths S x F T y t) (e : G.Outcome ≃ F.Outcome) (hk : ∀ i, G.K i = F.K (e i)) :
      Paths S x G (fun i => T (e i)) (fun i => y (e i)) (fun i => t (e i))

namespace Paths
variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {S : Set Wire} {x : Frame A} {F : Process A B} {T : F.Outcome → Set Wire}
  {y : F.Outcome → Frame B} {t : F.Outcome → Tape}

theorem safe (h : Paths S x F T y t) (hx : Good S x) :
    ∀ i, Good (T i) (y i) ∧ S ∪ Set.range x = T i ∪ Set.range (y i) := by
  induction h with
  | fixed h => exact fun _ => ⟨(h.safe hx).1,(h.safe hx).2.1⟩
  | bind _ _ ih ih' =>
    rintro ⟨i,j⟩
    obtain ⟨hh,he⟩ := ih hx i
    exact ⟨(ih' i hh j).1,he.trans (ih' i hh j).2⟩
  | rename _ e _ ih => exact fun i => ih hx (e i)

end Paths

end LinearQFT.Hardware
