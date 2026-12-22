import UnitaryQFT.Printer.LayerCorrection

/-! Both generated batches use the same calibration and the same signed product circuit. -/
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

structure InputsReady (S : Frame) (t : Layer.Settings) (p : S → ℕ) : Prop where
  graph : HasGraph S t.product.machine.net.reader
  seed : SeedAccess S (fun i => (t.product.outer.inputs (p i)).out.circuits)
  cuts : CutAccess S (fun i => (t.product.outer.inputs (p i)).out.output.layer.cuts)
  mean : DataAccess S (fun i =>
    let v := (t.product.outer.inputs (p i)).out.output
    ⟨v.mean,v.argument⟩) p (fun i => side t.widthConstant (p i))
  forward : DataAccess S (fun i =>
    let v := (t.product.outer.inputs (p i)).out.output
    ⟨v.forward,v.argument⟩) p (fun i => side t.widthConstant (p i))

namespace InputsReady

variable {t : Layer.Settings}

theorem pull (a : InputsReady S t p) (e : Along T S r) : InputsReady T t (p ∘ r) :=
  ⟨a.graph.pull e,a.seed.pull e,a.cuts.pull e,a.mean.pull e,a.forward.pull e⟩

theorem layers (a : InputsReady S t p) (fp : FastNat S p) (tp : Tiny S p)
    (hp : ∀ i, t.start ≤ p i)
    (h : Generates S (fun i => Outer.gates t.product.outer.z t.widthConstant t.product.outer.j * 2^p i)
      (fun i => t.product.outer.signed (p i) (t.product.ok.trans (t.ok.trans (hp i))))) :
    Generates S (fun i => t.product.factor * 2^p i)
      (fun i => t.product.run (p i) (t.ok.trans (hp i))) ∧
    Generates S (fun i => t.scale * 2^p i) (fun i => t.run (p i) (hp i)) := by
  have E (i : S) := t.ok.trans (hp i)
  have V (i : S) := t.product.ok.trans (E i)
  have H (i : S) := t.product.outer.fits (p i) (V i)
  have B (i : S) := t.product.valid (p i) (E i)
  have L (i : S) := (t.product.outer.valid (p i) (V i)).2.1
  have F (i : S) := (t.product.outer.valid (p i) (V i)).2.2
  have M := a.graph.productBatch (M:=t.product.machine) fp tp H B L F a.mean h
  exact ⟨M,a.graph.fourierBatch (M:=t.product.machine) (G:=t.product.factor)
    (v:=fun i => t.product.run (p i) (E i))
    (o:=fun i => (t.product.outer.inputs (p i)).out.output)
    fp tp B (fun i => (H i).large) L a.seed a.cuts a.forward M
    (fun i => (t.product.verified (E i)).1)⟩

end InputsReady

end UnitaryQFT.Preprocessing.Wired.Printer
