import UnitaryQFT.Printer.PrintPayload
import UnitaryQFT.Printer.PrintRefinement
import UnitaryQFT.Payloads.Certified

/-! The code for a batch is obtained by composing the row updates with the products. -/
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

theorem HasPorts.pipeline (q : HasPorts S R) (e : Indexing S u) (L : ∀ i, Matrices R (u i) α η)
    (fs : FastNat S s) (h : ∀ i, Ready choice (u i) (s i))
    {P : ∀ i, Circuit (Input (I i) (s i) × Payload (Row R (u i).count)
        (MaskBits R (u i).count) (Extra R (u i).count) (s i))}
    (Y : Generates S (fun i => phaseFactor R (m i)*(u i).count*(s i+1)) P) :
    Generates S (fun i => Payloads.total R (u i).count (s i) choice.group (m i))
      (fun i => Payloads.bundle (u i) (rowsOf R _) (maskOrder R _) (extraOrder R _)
        (Payloads.generated (L i) (h i)).plan (P i)) :=
  Generates.bundle e (e.count.rowIndex R) (e.count.mask R) (e.count.extras R)
    ((FastNat.const S 2).clog fs) (e.count.panels R (.const S choice.group))
    (.const S choice.group) (e.count.rows R) fs (q.payload e L fs h).plan Y

theorem HasPorts.batch (q : HasPorts S R) (fn : FastNat S n)
    (hm : ∀ i, Nonempty (Matrices R (Index.fin (n i)) α η))
    (fs : FastNat S s) (h : ∀ i, Ready choice (Index.fin (n i)) (s i))
    {l : ∀ i, Calibration.Lists (s i)} (u : SeedAccess S l)
    (v : ∀ i, (l i).Valid C) (j : ℕ) :
    Generates S (fun i => Payloads.total R (n i) (s i) choice.group (localFactor C j))
      (fun i => Payloads.runBatch (hm i) (h i) (Wired.localList (s i) j (l i).product)) := by
  let e := Indexing.fin fn
  unfold Payloads.runBatch Payloads.pipeline
  apply q.pipeline (m:=fun _ => localFactor C j) e (fun i => Classical.choice (hm i)) fs h
  exact (q.localProducts e (fun i => (h i).nonempty) u fs (fun i => (h i).word) v j)

end UnitaryQFT.Preprocessing.Wired.Printer
