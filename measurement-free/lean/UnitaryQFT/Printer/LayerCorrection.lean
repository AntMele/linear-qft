import UnitaryQFT.Printer.LayerGroup

/-! The product batch and Fourier batch read different coefficient tables. Each calls the same inverse circuit once. -/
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
open Outer (count)
variable {M : Compact.Machine} {z : Inner.Setup} {G J : ℕ}
  {l : ∀ i, Calibration.Lists (side C (p i))}
  {o : ∀ i, Recenter.Output (side C (p i))}
  {v : ∀ i, Circuit (Outer.Domain C (p i))}

theorem HasGraph.productBatch (t : HasGraph S M.net.reader) (fp : FastNat S p) (tp : Tiny S p)
    (h : ∀ i, Outer.Ready z C (p i)) (hc : ∀ i, Slot.Fits M (p i) (side C (p i)))
    (hl : ∀ i, (l i).Valid C) (hr : ∀ i, Recenter.Verified C J (p i) (l i) (o i))
    (q : DataAccess S (fun i => ⟨(o i).mean,(o i).argument⟩) p (fun i => side C (p i)))
    (hv : Generates S (fun i => Outer.gates z C J * 2^p i)
      (fun i => Outer.layer (h i) J (l i))) :
    Generates S (fun i => Correction.cost z M C J * 2^p i)
      (fun i => Correction.build (h i) (hc i) J (l i) (o i)) := by
  have P := fp.two tp
  have N := fp.count tp
  have F := fp.side C tp
  have W := N.mul F
  have E := (Indexing.fin N).bits F
  have Y := t.inverse (fun i => Outer.Domain C (p i)) (fp.multiplicity z tp) fp tp F hc q
  have V (i : S) := (Outer.layer_size (h i) (hl i) (hr i)).seq
    (Slot.size (A:=Outer.Domain C (p i)) (hc i) (Digits.Data.mk (o i).mean (o i).argument)
      (Outer.power z (p i)))
  apply ((hv.seq Y).normalize (E.join E W) (W.add W) V P (Map.cut P)).mono
  intro i
  have hh : 0 < 2 ^ p i := by positivity
  unfold Correction.cost
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem HasGraph.fourierBatch (t : HasGraph S M.net.reader) (fp : FastNat S p) (tp : Tiny S p)
    (hc : ∀ i, Slot.Fits M (p i) (side C (p i))) (hp : ∀ i, 16 ≤ p i)
    (hl : ∀ i, (l i).Valid C) (sc : SeedAccess S l)
    (r : CutAccess S (fun i => (o i).layer.cuts))
    (q : DataAccess S (fun i => ⟨(o i).forward,(o i).argument⟩) p (fun i => side C (p i)))
    (hv : Generates S (fun i => G*2^p i) v) (sz : ∀ i, Size (v i) (G*2^p i)) :
    Generates S (fun i => Layer.gates M C G * 2^p i)
      (fun i => Layer.build (hc i) (v i) (l i) (o i)) := by
  have P := fp.two tp
  have N := fp.count tp
  have F := fp.side C tp
  have Y := t.inverse (fun i => Layer.Inputs C (p i)) N fp tp F hc q
  have U := Generates.group (o:=o) fp tp hv sc r hl hp (fun i => (hc i).short)
  have V (i : S) := (Layer.group_size (sz i) (hl i) (hp i) (hc i).short (o i)).seq
    (Slot.size (A:=Layer.Inputs C (p i)) (hc i) (Digits.Data.mk (o i).forward (o i).argument)
      (count (p i)))
  apply ((U.seq Y).normalize (Order.words _ F) (N.mul F) V P (Map.cutoff P)).mono
  intro i
  have hh : 0 < 2 ^ p i := by positivity
  unfold Layer.gates
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

end UnitaryQFT.Preprocessing.Wired.Printer
