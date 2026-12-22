import UnitaryQFT.Printer.CheckPadding
import UnitaryQFT.Printer.RowIndicators
import UnitaryQFT.Printer.Acceptance
import UnitaryQFT.BitPlans.Sampler

/-! Printing the test for the selected rows of the sparse system. -/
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
open Encoding.Sparse
variable {w : S → ℕ} {l : S → ℕ} {A : S → Type} [∀ i, Reg (A i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Key (Pos (A i))]
variable {E : ∀ i, Sparse.Cell (I i) (J i) (K i) ↪ Fin (n i) × Fin (k i)}
    {rows : ∀ i, Finset (I i) → Finset (J i)}
    {c₀ : ∀ i, Code (rowIndicators (rows i)) (b i)}
    {c₁ : ∀ i, Code (rowList (m:=m i) (a:=a i) (E i) (rows i)) (b i)}

namespace Codes

theorem seedOk (e : Indexing S u) (f : Indexing S v) (q : Indexing S z)
    (fn : FastNat S n) (fk : FastNat S k) (fs : FastNat S s) (ft : FastNat S w)
    (fa : FastNat S a) (m : S → ℕ)
    (hn : ∀ i, (Code.cellIndex (u i) (v i) (z i)).count ≤ n i*k i)
    {c₂ : ∀ i, Code (rowList (m:=m i) (a:=a i)
      (Code.layoutOf (Code.cellIndex (u i) (v i) (z i)) (hn i)) (rows i)) (b i)}
    (y : Codes S c₂) :
    Codes S (fun i => Code.seedOk (u i) (v i) (z i) (s i) (w i) (hn i) (c₂ i)) := by
  unfold Code.seedOk
  apply Codes.weaken
  apply Codes.same
  exact ((seedIndex fa n k m).both ((seedGroups a fn fk m).both y)).thenDo
    (verify e f q fn fk fs ft fa (fn.mul fk).countWidth hn (fun i => (width_count _).2.1))
    (f.checkOrder fa fn fk) (fa.add ((fn.mul fk).add f.count))

theorem sampleKey (e : Indexing S u) (f : Indexing S v) (q : Indexing S z)
    (fn : FastNat S n) (fk : FastNat S k) (fs : FastNat S s) (ft : FastNat S w)
    (fa : FastNat S a) (fm : FastNat S m)
    (hn : ∀ i, (Code.cellIndex (u i) (v i) (z i)).count ≤ n i*k i)
    (y : Codes S c₀)
    (h : ∀ i, ∀ W : Finset (I i), W ≠ ∅ → W.card ≤ w i →
      a i+n i+4*k i*w i+2 ≤ (rows i W).card ∧ (rows i W).card ≤ m i) :
    Codes S (fun i => Code.sampleKey (u i) (v i) (z i) (s i) (w i)
      (a i) (m i) (hn i) (c₀ i) (h i)) := by
  let E' := fun i => Code.layoutOf (Code.cellIndex (u i) (v i) (z i)) (hn i)
  have H := Codes.seedRows (E:=E') ((e.cellIndex f q).layout (hn:=hn) fk) e fn fk a m y
  have V := Codes.seedOk e f q fn fk fs ft fa m hn H
  unfold Code.sampleKey
  apply Codes.weaken
  apply Codes.both
  · apply Codes.both (seedTag S a n k m)
    exact Codes.accepts fa fn fk fm V (Codes.seedHeight f fm H)
      (fun i => key_bounds (E' i) (h i))
  exact (seedIndex fa n k m).both (seedGroups a fn fk m)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
