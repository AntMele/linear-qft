import UnitaryQFT.Printer.RowViews
import UnitaryQFT.Printer.Copies

/-! The two reflections use the same test on the work qubits with opposite signs. -/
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

theorem Generates.mirror (s : S → ℕ) (fb : FastNat S b) (v : Bool) :
    Generates S (fun i => 441*b i+65) (fun i => Layer.mirror (s i) (b i) v) :=
  (Generates.compare fb (Fast.fixed S true) (Fast.fixed S v)
    (Map.const _ (Fast.fixed S false))).right _

theorem Generates.liftBatch {v : ∀ i, Circuit (Fin (n i) → Word (s i) × Word (b i))}
    (z : Generates S g v) (fn : FastNat S n) (fb : FastNat S b) :
    Generates S (fun i => 9*g i+2*(n i*(441*b i+65))) (fun i => Layer.liftBatch (v i)) := by
  have P := ((FastNat.const S 441).mul fb).add (.const S 65)
  have E (q : Bool) := (Generates.mirror s fb q).repeatAt P fn
  exact (z.seq ((E false).seq (z.adj.seq ((E true).seq z)))).mono (by intro i; omega)

end UnitaryQFT.Preprocessing.Wired.Printer
