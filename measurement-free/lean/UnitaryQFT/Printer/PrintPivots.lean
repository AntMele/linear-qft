import UnitaryQFT.Printer.RowEdges
import UnitaryQFT.Printer.RowChange
import UnitaryQFT.Pivots.Sampling

/-! The same graph queries suffice both to select rows and to update them. -/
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


theorem FastNat.extras (R : Encoder.Reader) (fn : FastNat S n) :
    Indexing S (fun i => extraOrder R (n i)) :=
  Indexing.fin ((fn.rows R).output R)

theorem FastNat.panels (R : Encoder.Reader) (fn : FastNat S n) (fk : FastNat S k) :
    FastNat S (fun i => Pivots.panels R (n i) (k i)) :=
  ((((fn.rowIndex R).cellIndex (fn.rowIndex R) (fn.extras R)).count.add fk).sub (.const S 1)).div fk

namespace HasPorts

theorem markInputs (q : HasPorts S R) (e : Indexing S u) (L : ∀ i, Matrices R (u i) α η)
    (hn : ∀ i, 0 < (u i).count) :
    Codes S (fun i => Pivots.markInputs (L i)) :=
  Codes.enabled (Indexing.fin (e.count.span R))
    (Indexing.fin (((FastNat.const S 2).mul (e.count.span R)).output R))
    (q.three (.const S 1) e.count hn) (fun i => (L i).left_prints)

theorem readRows (q : HasPorts S R) (e : Indexing S u) (L : ∀ i, Matrices R (u i) α η)
    (hn : ∀ i, 0 < (u i).count) :
    Codes S (fun i => Pivots.readRows (L i) (hn i)) :=
  (e.count.edges R hn).rows (e.count.mask R) (e.count.rowIndex R) (q.markInputs e L hn)

theorem setRows (q : HasPorts S R) (e : Indexing S u) (L : ∀ i, Matrices R (u i) α η)
    (hn : ∀ i, 0 < (u i).count) :
    Codes S (fun i => Pivots.setRows (L i) (hn i)) :=
  (e.count.edges R hn).change (e.count.mask R) (e.count.rowIndex R)
    (q.three (.const S 1) e.count hn) (FastNat.repeated R (.const S 1) e.count hn)
    (fun i => (L i).left_prints) (fun i => Matrices.right_prints (hn i)) (q.markInputs e L hn)

theorem sampleCode (q : HasPorts S R) (e : Indexing S u) (L : ∀ i, Matrices R (u i) α η)
    (fs : FastNat S s) (h : ∀ i, Ready choice (u i) (s i)) :
    Codes S (fun i => Pivots.sampleCode (L i) choice (h i)) := by
  let k := FastNat.const S choice.group
  let F := e.count.rowIndex R
  unfold Pivots.sampleCode
  exact Codes.sampleKey F F (e.count.extras R) (e.count.panels R k) k fs
    (e.count.div (k.pow 2)) ((FastNat.const S 2).clog fs) F.count
    (fun i => capacity R (u i).count choice.positive)
    (q.readRows e L (fun i => (h i).nonempty))
    (fun i W hW _ => sufficient (L i) choice (h i) W hW)

end HasPorts

end UnitaryQFT.Preprocessing.Wired.Printer
