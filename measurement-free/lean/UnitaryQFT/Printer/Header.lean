import UnitaryQFT.Printer.GatePages

/-! The five seed dimensions and three cutoffs occupy one fixed-size header. The calibration bounds control the bit lengths of all eight entries. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
variable {l : ∀ i, Calibration.Lists (s i)} {u : S → Calibration.Cuts}

def header {s : ℕ} (l : Calibration.Lists s) (u : Calibration.Cuts) : Page :=
  ⟨#[l.width,l.work,l.scratch,l.product.length,l.fourier.length,u.a,u.b,u.c]⟩

theorem readHeader (fs : FastNat S s) (fp : FastNat S p) (tp : Tiny S p)
    (vl : ∀ i, (l i).Valid C) (vu : ∀ i, (u i).Valid (Fourier.resolution (p i)))
    (hdr : Page.Loaded S 0 (fun i => header (l i) (u i)))
    (prod : GatePages.Stored S 1 (fun i => GatePages.fill (l i).product))
    (fourier : GatePages.Stored S 4 (fun i => GatePages.fill (l i).fourier)) :
    SeedAccess S l ∧ CutAccess S u := by
  have B := ((FastNat.const S C).mul fs).bits
  have R := (fp.resolution.two tp.resolution).bits
  have f {x : S → ℕ} (n : ℕ) (h : Narrow S x)
      (e : ∀ i, (header (l i) (u i)).atIndex n = x i) :=
    hdr.get (FastNat.const S n) h e
  have fw : FastNat S (fun i => (l i).width) :=
    f 0 (B.le fun i => (vl i).right) (fun _ => rfl)
  have fa : FastNat S (fun i => (l i).work) :=
    f 1 (B.le fun i => by have := (vl i).allocated; omega) (fun _ => rfl)
  have fb : FastNat S (fun i => (l i).scratch) :=
    f 2 (B.le fun i => by have := (vl i).allocated; omega) (fun _ => rfl)
  have fg : FastNat S (fun i => (l i).product.length) :=
    f 3 (B.le fun i => (vl i).prod_length) (fun _ => rfl)
  have ft : FastNat S (fun i => (l i).fourier.length) :=
    f 4 (B.le fun i => (vl i).fourier_length) (fun _ => rfl)
  refine ⟨⟨fw,fa,fb,fg,ft,GatePages.lists prod fw fg,GatePages.lists fourier ((fs.add fa).add fb) ft⟩,?_,?_,?_⟩
  · exact f 5 (R.le fun i => (vu i).1.trans ((vu i).2.1.trans (vu i).2.2)) (fun _ => rfl)
  · exact f 6 (R.le fun i => (vu i).2.1.trans (vu i).2.2) (fun _ => rfl)
  · exact f 7 (R.le fun i => (vu i).2.2) (fun _ => rfl)

theorem selector {C J p : ℕ} {l : Calibration.Lists (side C p)}
    {o : Recenter.Output (side C p)} (v : Recenter.Verified C J p l o) :
    o.layer.cuts.Valid (Fourier.resolution p) := by
  rw [show o.layer = (tables C J p l).out.2 from congrArg Prod.snd v.original]
  exact v.base.selector

end UnitaryQFT.Preprocessing.Wired.Printer
