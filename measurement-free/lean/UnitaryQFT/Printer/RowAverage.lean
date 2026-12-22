import UnitaryQFT.Printer.RowShift
import UnitaryQFT.Printer.ReflectRows

/-! Averaging a batch uses one call to the product circuit and one call to its inverse. -/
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

variable {v : ∀ i, Circuit (Batch.Input (Fin (n i)) (s i))}

theorem Generates.pairs (hv : Generates S g v) :
    Generates S g (fun i => Layer.pairs (v i)) :=
  hv.view (Order.rowPair n _ _).go

theorem Generates.firstRow (hv : Generates S g v)
    (B : S → Type) [∀ i, Reg (B i)] [∀ i, Key (Pos (B i))] :
    Generates S g (fun i => Layer.first (v i) (B i)) :=
  (hv.pairs.rowLeft (fun i => B i × Word (s i))).rowView (Map.beforeShift s B)

theorem Generates.lastRow (hv : Generates S g v)
    (B : S → Type) [∀ i, Reg (B i)] [∀ i, Key (Pos (B i))] :
    Generates S (fun i => 7*g i) (fun i => Layer.last (v i) (B i)) :=
  (hv.pairs.adj.rowLeft (fun i => B i × Word (s i))).rowView (Map.afterShift s B)

theorem Generates.rowAverage {y : ∀ i, Circuit (Word (s i) × B i)}
    (hv : Generates S g v) (hy : Generates S h y) (fn : FastNat S n)
    (fs : FastNat S s) (fh : FastNat S h) :
    Generates S (fun i => 8*g i+n i*(h i+172*s i+2))
      (fun i => Layer.average (v i) (y i)) := by
  have P := ((FastNat.const S 78).mul fs).succ
  have R := ((Generates.prepare fs).right (fun i => Word (s i) × B i)).repeatAt
    ((FastNat.const S 2).mul fs) fn
  have X := (Generates.fromInput fs B).repeatAt P fn
  have Y := (Generates.toOutput fs B).repeatAt P fn
  have V := (hy.left (fun i => Word (s i) × Word (s i))).repeatAt fh fn
  apply (R.seq ((hv.firstRow B).seq (X.seq (V.seq
    ((hv.lastRow B).seq (Y.seq R.adj)))))).mono
  intro i
  ring_nf
  exact le_rfl

theorem Generates.transform (hv : Generates S g v) (l : Lists S h gs)
    (fn : FastNat S n) (fs : FastNat S s) (fw : FastNat S w) (fa : FastNat S a)
    (fm : FastNat S m) (fh : FastNat S h) (q : CutAccess S u) :
    Generates S (fun i => Layer.expense (g i) (n i) (s i) (w i) (a i) (m i) (h i))
      (fun i => Layer.transform (gs i) (v i) (u i) (m i)) := by
  have E := Generates.tuned fs fw fa fm l q
  have P := fh.add ((FastNat.const S 2000010).mul fm.succ)
  have V := hv.rowAverage E fn fs P
  have W := fw.add (fa.add fm)
  have O := Order.packing (B:=fun i => Word (w i+(a i+m i)))
    (D:=fun i => Word (s i) × Word (s i)) (fun i => Word (s i))
    (orderWord _) (orderFinSum fs s) W
  have D := W.add (fs.add fs)
  have H := V.rowView (B:=fun i => Word (s i) × Word (w i+(a i+m i)+(s i+s i)))
    (o:=fun i => Layer.packing (Word (s i)) (wordOrder _) (bothOrder (s i))) O.go
  exact ((H.liftBatch fn D).rowHide fn (orderWord _) D).mono fun _ => Nat.le_add_right ..

end UnitaryQFT.Preprocessing.Wired.Printer
