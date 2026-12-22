import UnitaryQFT.Printer.JobQueries
import UnitaryQFT.Printer.MixingRows

/-! Generate the phase correction requested at one occupied slot and then at every slot. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ}
open BitPlans Replicate
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {p w J L : S → ℕ} {l : ∀ i, Codec (A i) (a i)} {x : ∀ i, Codec (B i) (b i)}
    {c : Compact.Machine}

open Drawing
variable {s t j w₁ : S → ℕ}
open Strips
variable {D₀ : ℕ} {u : ∀ i, Strips.Ready (p i) (s i+t i) (h i) (b i) D₀}
open Routing Events
variable {E : ∀ i, Pos (A i) ≃ Fin (a i)} {F : ∀ i, Pos (B i) ≃ Fin (b i)}
variable {v : S → Fin 3}

namespace Blocks

theorem digitFlag (p s t : S → ℕ) :
    Blocks S (fun i => digitBlock (p i) (s i) (t i)) := by
  let R := Pins.root S (fun i => Pixel (p i) (s i) (t i))
  let X := R.snd.snd.fst.fst.snd.fst
  unfold digitBlock
  apply Blocks.bound
  apply Blocks.same
  exact flags ((R.snd.snd.snd.flag.inv.both X.snd.flag).both X.fst.flag)

theorem slotEffect (z : ShortData S p (fun i => s i+t i) h b)
    (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Blocks S (fun i => effectBlock (u i)) := by
  let R := Pins.root S (fun i => Pixel (p i) (s i) (t i))
  let U := R.snd.fst.fst.pair R.snd.snd.fst.snd
  let G := (Packed.grid fs ft).pins
  let X := G.pair G
  let V := Layout.pixel fp fs ft
  have H := U.project X.order X.width (Codes.canvas fs ft)
  unfold effectBlock
  apply Blocks.bound
  exact (choose V.order V.width R.snd.snd.fst.fst.fst.flag
    (digitFlag p s t) (baseBlock (q:=u) z _)).filter H

theorem slotBlock (z : ShortData S p (fun i => s i+t i) h b)
    (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Blocks S (fun i => pixelBlock (u i)) := by
  let R := Pins.root S (fun i => Pixel (p i) (s i) (t i))
  let V := Layout.pixel fp fs ft
  have Y := slotEffect (u:=u) z fp fs ft
  unfold pixelBlock
  apply Blocks.bound
  exact (choose V.order V.width R.snd.fst.snd.flag Y.star Y).guard R.fst.flag V.order V.width

variable {hw : ∀ i, Window c (n i) (p i) (w i)}

theorem slots (z : ShortData S p (fun i => s i+t i) h b)
    (fn : FastNat S n) (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Blocks S (fun i => registerBlock (hw i) (u i)) := by
  let R := Pins.root S (fun i => Answered (n i) (p i) (w i) (s i) (t i))
  let V := Layout.pixel fp fs ft
  have Y := slotBlock (u:=u) z fp fs ft
  unfold registerBlock
  apply Blocks.bound
  apply Blocks.product fn (((FastNat.const S 55).mul V.width).add ((FastNat.const S pixelCost).mul fp))
  intro T r l j hj
  let X := R.pull l
  have K : Fast T (fun i => (j i).castLE (hw (r i)).enough) := ⟨hj.quick,hj.bound⟩
  apply Pins.act _ (V.order.pull l) (V.width.pull l) (Y.transport l)
  exact (X.fst.fst.fst.idx hj).pair (((X.fst.fst.snd.idx hj).snd).pair
    ((X.fst.snd.idx hj).pair (X.snd.idx K)))

end Blocks

end UnitaryQFT.Preprocessing.Wired.Printer
