import UnitaryQFT.Printer.PrintSigned
import UnitaryQFT.Printer.FieldLoad
import UnitaryQFT.Printer.PrintPivots
import UnitaryQFT.Payloads.Pipeline

/-! Generating the sign, the shift registers and the complete row update from the two fixed networks. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {I J K : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (K i)]
    {u : ∀ i, Index (I i)} {v : ∀ i, Index (J i)} {z : ∀ i, Index (K i)}
    {c : ∀ i, Net (I i) (J i)} {t : ∀ i, Net (J i) (K i)}
    {x : ∀ i, Net (I i) (K i)} {dir : Option Bool}
open Pivots Encoding.Sparse
variable {M : ∀ i, Matrix (J i) (I i) ℤ} {j₀ : S → Fin 3}
open Arguments
variable {α η : ℝ} {choice : Pivots.Choice R α η}
    {L : ∀ i, Matrices R (u i) α η} {valid : ∀ i, Ready choice (u i) (s i)}


open Payloads

theorem HasPorts.payload (q : HasPorts S R) (e : Indexing S u) (L : ∀ i, Matrices R (u i) α η)
    (fs : FastNat S s) (h : ∀ i, Ready choice (u i) (s i)) :
    Codes S (fun i => Payloads.generated (L i) (h i)) := by
  let k := FastNat.const S choice.group
  let F := e.count.rowIndex R
  let X := F.cellIndex F (e.count.extras R)
  have V := fun i => (h i).nonempty
  have B := X.layout (hn:=fun i => capacity R (u i).count choice.positive) k
  exact Codes.loadFields (E:=fun i => gatherCells R (u i).count choice.positive)
    (δ:=fun i => adjust (L i) (V i)) B F (e.count.mask R) (e.count.extras R)
    ((FastNat.const S 2).clog fs) (e.count.panels R k) k F.count fs
    (q.sampleCode e L fs h) (q.second (.const S 1) e.count V)
    (fun i => (L i).extra) (q.setRows e L V)

theorem Generates.bundle
    {w : ∀ i, Plan (Payloads.Source (I i) (J i) (K i) (a i) (n i) (k i) (m i) (s i))
      ((Bool × Bool) × Payload (I i) (J i) (K i) (s i))}
    {D : S → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Key (D i)]
    {idx : ∀ i, Index (D i)}
    {C : ∀ i, Circuit (Input (D i) (s i) × Payload (I i) (J i) (K i) (s i))}
    (L : Indexing S idx) (e : Indexing S u) (f : Indexing S v) (q : Indexing S z)
    (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k) (fm : FastNat S m)
    (fs : FastNat S s) (Y : Plans S g w) (Z : Generates S h C) :
    Generates S (fun i => Payloads.bundleCost (idx i).count (u i).count (v i).count (z i).count
      (a i) (n i) (k i) (m i) (s i) (g i) (h i))
      (fun i => Payloads.bundle (idx i) (u i) (v i) (z i) (w i) (C i)) := by
  let V := L.count.mul fs
  exact Generates.signed ((L.bits fs).join (L.bits fs) V) (outputOrderFast e f q fs)
    (randomOrderFast e f q fa fn fk fm fs) (V.add V)
    (((e.count.mul fs).add f.count).add (q.count.mul fs))
    ((fa.initial fn fk fm).add (f.count.add ((e.count.mul fs).add (q.count.mul fs)))) Y Z

end UnitaryQFT.Preprocessing.Wired.Printer
