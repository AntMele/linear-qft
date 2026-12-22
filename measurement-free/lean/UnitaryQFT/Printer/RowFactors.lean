import UnitaryQFT.Printer.MixingRows

/-! Only the third factor of each row uses the adjoint. Concatenate the three lists, then the rows. -/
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

theorem headRow (z : ShortData S p (fun i => s i+t i) h b)
    (fs : FastNat S s) (ft : FastNat S t) (fv : Fast S v) :
    Blocks S (fun i => headBlock (u i) (v i)) := by
  let R := Pins.root S (fun i => Line (s i) (t i))
  let C := Layout.header (fs.add ft)
  let V := Layout.line fs ft
  have H := R.snd.fst.project C.order C.width (Codes.current _ fv)
  have W := (startRow (u:=u) z fs ft fv).guard H V.order V.width
  apply Blocks.branch (P:=fun i => v i = 2) (fv.sameIndex (Fast.constant S 2))
  · intro T r l h
    simp only [headBlock,dif_pos (h _)]
    apply Blocks.bound
    apply Blocks.same
    apply Blocks.star
    apply Blocks.bound
    exact W.transport l
  intro T r l h
  simp only [headBlock,dif_neg (h _)]
  apply Blocks.bound
  apply Blocks.same
  apply Blocks.bound
  exact W.transport l

theorem frontRow (z : ShortData S p (fun i => s i+t i) h b)
    (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Blocks S (fun i => frontBlock (u i)) := by
  unfold frontBlock
  apply Blocks.bound
  apply Blocks.prod (mixRow (u:=u) z fs ft)
  apply Blocks.product (.const S 3) ((FastNat.const S (turned D₀)).mul fp)
  intro T r l j hj
  exact headRow (u:=fun i => u (r i)) (z.pull l) (fs.pull l) (ft.pull l) hj

theorem factors (z : ShortData S p (fun i => s i+t i) h b)
    (fm : FastNat S m) (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Blocks S (fun i => factorsBlock (m i) (u i)) := by
  let V := Layout.line fs ft
  let R := Pins.root S (fun i => Returned (m i) (s i) (t i))
  have P := frontRow (u:=u) z fp fs ft
  unfold factorsBlock
  apply Blocks.bound
  apply Blocks.product fm (((FastNat.const S 55).mul V.width).add
    ((FastNat.const S (linePrice D₀)).mul fp))
  intro T r l j hj
  let L := R.pull l
  apply Pins.act _ (V.order.pull l) (V.width.pull l) (P.transport l)
  unfold lineAt
  apply Pins.pair (L.fst.fst.idx hj)
  apply Pins.pair (L.fst.snd.idx hj)
  apply Pins.array
  intro U q r' a ha
  have H := (orderFinProd (m ∘ r ∘ q) (.const U 3)).go.app ((hj.pull r').pair ha)
  exact (L.snd.pull r').idx H

theorem ordinaryBatch (z : ShortData S p (fun i => s i+t i) h b)
    (fm : FastNat S m) (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Blocks S (fun i => ordinaryBlock (m i) (u i)) := by
  let V := Packed.grid fs ft
  let R := Pins.root S (fun i => Boxes (m i) (s i) (t i))
  have P := localPhase (u:=u) z fs ft
  unfold ordinaryBlock
  apply Blocks.bound
  apply Blocks.product fm (((FastNat.const S 55).mul V.width).add
    ((FastNat.const S (Drawing.fee D₀)).mul fp))
  intro T r l j hj
  exact ((R.pull l).idx hj).act (V.order.pull l) (V.width.pull l) (P.transport l)

end Blocks

end UnitaryQFT.Preprocessing.Wired.Printer
