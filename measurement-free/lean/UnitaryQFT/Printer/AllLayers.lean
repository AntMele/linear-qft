import UnitaryQFT.Printer.PrintBatch
import UnitaryQFT.Printer.LayerProgram
import UnitaryQFT.Printer.SecondGraph

/-! Print the signed products and both corrected layers with the tables prepared for this width. -/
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

open Payloads Pivots

private theorem outerAllowance {z : Inner.Setup} {p C : ℕ} (h : Outer.Ready z C p) (j : ℕ) :
    Payloads.total z.reader (Outer.count p) (side C p) z.group (localFactor C j) ≤
      Outer.gates z C j * 2^p := by
  have B := h.space.large
  have K : z.group ≤ Outer.count p :=
    (Nat.le_mul_of_pos_right _ (show 0 < 3*(Nat.clog 2 (side C p)+1) by omega)).trans B
  have L : Nat.clog 2 (side C p) ≤ Outer.count p :=
    (by omega : Nat.clog 2 (side C p) ≤ 3*(Nat.clog 2 (side C p)+1)).trans
      ((Nat.le_mul_of_pos_left _ z.positive).trans B)
  exact (Payloads.linear z.reader (Outer.positive p) z.positive K L
    (Payloads.fits z.reader (Outer.count_le h.large) h.divisor_ok)).trans (h.gate_count j)

theorem signedProducts (u : Outer.Parameters) (a : HasPorts S u.z.reader)
    (b : SeedAccess S (fun i => (u.inputs (p i)).out.circuits)) (fp : FastNat S p)
    (tp : Tiny S p) (hp : ∀ i, u.start ≤ p i) :
    Generates S (fun i => Outer.gates u.z u.C u.j * 2^p i)
      (fun i => u.signed (p i) (hp i)) := by
  have h := fun i => u.fits (p i) (hp i)
  have f := fun i => (u.valid (p i) (hp i)).2.1
  unfold Outer.Parameters.signed Outer.layer Inner.Setup.generate
  apply Generates.mono _ (fun i => outerAllowance (h i) u.j)
  exact a.batch (fp.count tp) (fun i =>
    u.z.matrices (Index.fin (Outer.count (p i))) (h i).space.nonempty)
    (fp.side u.C tp) (fun i => (h i).space.ready) b f u.j

theorem InputsReady.generate {t : Layer.Settings} (a : InputsReady S t p)
    (q : HasPorts S t.product.outer.z.reader) (fp : FastNat S p) (tp : Tiny S p)
    (hp : ∀ i, t.start ≤ p i) :
    Generates S (fun i => t.product.factor * 2^p i)
      (fun i => t.product.run (p i) (t.ok.trans (hp i))) ∧
    Generates S (fun i => t.scale * 2^p i) (fun i => t.run (p i) (hp i)) :=
  a.layers fp tp hp (signedProducts _ q a.seed fp tp (fun i => t.product.ok.trans (t.ok.trans (hp i))))

/-- The remaining pages are arbitrary. Both printers use only the two graph readers
and the seed information for this width. -/
theorem printLayers (t : Layer.Settings) (fp : FastNat S p) (tp : Tiny S p)
    (hp : ∀ i, t.start ≤ p i) (next : S → Bank)
    (he : ∀ i, S.bank i = panelsBank t (p i) (next i)) :
    Generates S (fun i => t.product.factor * 2^p i)
      (fun i => t.product.run (p i) (t.ok.trans (hp i))) ∧
    Generates S (fun i => t.scale * 2^p i) (fun i => t.run (p i) (hp i)) := by
  obtain ⟨a,q⟩ := panelsBank_ready t fp tp hp next he
  exact a.generate q fp tp hp

end UnitaryQFT.Preprocessing.Wired.Printer
