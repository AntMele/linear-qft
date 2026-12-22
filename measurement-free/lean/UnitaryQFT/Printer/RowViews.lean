import UnitaryQFT.Printer.LayerSeed

/-! Each wires map acts on the row index and on a position inside that row. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}
  {u : S → Calibration.Cuts} {gs : ∀ i, List (Gate (s i+w i+a i))}

theorem Order.rowPair (n : S → ℕ) (X Y : S → Type)
    [∀ i, Key (X i)] [∀ i, Key (Y i)] :
    Order S (fun i => Layer.groupWires (n i) (X i) (Y i)) := by
  constructor
  · constructor
    intro T r l j hj
    apply Fast.either hj
    · intro U u v x hx he
      simp only [he,Layer.groupWires,Equiv.coe_fn_mk]
      exact hx.fst.pair (hx.snd.inl _)
    · intro U u v x hx he
      simp only [he,Layer.groupWires,Equiv.coe_fn_mk]
      exact hx.fst.pair (hx.snd.inr _)
  · constructor
    intro T r l j hj
    apply Fast.either hj.snd
    · intro U u v x hx he
      have hj' (i : U) : j (u i) = ((j (u i)).1, Sum.inl (x i)) :=
        Prod.ext rfl (he i)
      conv => arg 2; ext i; rw [hj' i]
      exact ((hj.fst.pull v).pair hx).inl _
    · intro U u v x hx he
      have hj' (i : U) : j (u i) = ((j (u i)).1, Sum.inr (x i)) :=
        Prod.ext rfl (he i)
      conv => arg 2; ext i; rw [hj' i]
      exact ((hj.fst.pull v).pair hx).inr _

namespace Generates

theorem rowView {y : ∀ i, Circuit (Fin (n i) → A i)}
    {o : ∀ i, Pos (A i) ≃ Pos (B i)}
    (z : Generates S g y) (f : Map S (fun i => ⇑(o i))) :
    Generates S g (fun i => Layer.rowView (y i) (o i)) :=
  z.view ((Map.refl S _).prod f)

theorem rowLeft {y : ∀ i, Circuit (Fin (n i) → A i)}
    (z : Generates S g y) (B : S → Type) [∀ i, Reg (B i)] [∀ i, Key (Pos (B i))] :
    Generates S g (fun i => Layer.rowLeft (y i) (B i)) :=
  (z.left (fun i => Fin (n i) → B i)).view (Order.rowPair n _ _).go

theorem rowHide {y : ∀ i, Circuit (Fin (n i) → A i × B i)}
    {o : ∀ i, Pos (B i) ≃ Fin (b i)} (z : Generates S g y)
    (fn : FastNat S n) (E : Order S o) (fb : FastNat S b) :
    Generates S g (fun i => Layer.rowHide (y i) (o i)) :=
  (z.view (e:=fun i => (Layer.sep (n i) (A i) (B i)).symm)
    (Order.rowPair n _ _).back).hide (E.array (A:=B) fb n) (fn.mul fb)

end Generates

end UnitaryQFT.Preprocessing.Wired.Printer
