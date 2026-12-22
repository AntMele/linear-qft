import UnitaryQFT.Printer.FieldShift
import UnitaryQFT.Payloads.Load

/-! The sampler and sign circuit share the input width and address order. -/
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
open Arguments Payloads
variable {E : ∀ i, Sparse.Cell (I i) (I i) (K i) ↪ Fin (n i) × Fin (k i)}
    {D : S → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Key (D i)]
    {idx : ∀ i, Index (D i)} {field : ∀ i, D i → Sparse.Cell (I i) (I i) (K i)}
variable {N : ∀ i, Matrix (K i) (I i) ℤ} {net : ∀ i, Net (I i) (K i)}
    {δ : ∀ i, Change (I i) (J i)} {hc : ∀ i, Code (applyChange (δ i)) (b i)}


theorem FastNat.initial (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k)
    (fm : FastNat S m) :
    FastNat S (fun i => Payloads.initialWidth (a i) (n i) (k i) (m i)) :=
  (FastNat.const S 2).add (fa.add ((fn.mul ((FastNat.const S 1).add fk)).add fm))

theorem randomOrderFast (e : Indexing S u) (f : Indexing S v) (q : Indexing S z)
    (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k)
    (fm : FastNat S m) (fs : FastNat S s) :
    Order S (fun i => Payloads.randomOrder (u i) (v i) (z i)
      (a i) (n i) (k i) (m i) (s i)) :=
  (orderRaw fa fn fk m).join (shiftOrderFast e f q fs) (fa.initial fn fk fm)

theorem Codes.loadFields {rows : ∀ i, Finset (I i) → Finset (I i)}
    {C : ∀ i, Code (Encoding.Sparse.selector (a:=a i) (m:=m i) (E i) (s i) (w i) (rows i)) (g i)}
    (X : Map S (fun i => (E i).toFun)) (e : Indexing S u) (f : Indexing S v)
    (q : Indexing S z) (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k)
    (fm : FastNat S m) (fs : FastNat S s)
    (hC : Codes S C) (y : Flows S none (fun _ => 1) d net)
    (hp : ∀ i, (net i).Prints (N i) (d i)) (Y : Codes S hc) :
    Codes S (fun i => Payloads.load (E i) (u i) (v i) (z i) (C i) (hp i) (hc i)) := by
  let V := fun i => Payloads.Source (I i) (J i) (K i) (a i) (n i) (k i) (m i) (s i)
  have D := f.count.add ((e.count.mul fs).add (q.count.mul fs))
  have A := fa.initial fn fk fm
  have B := Codes.read (t:=fun i => fun p => Sum.inr (Sum.inl p))
    (f:=fun i => fun x : V i => x.1) ⟨fun _ _ h => (h.inl _).inr _⟩
    (orderRaw fa fn fk m) A (fun _ _ _ => rfl)
  have W := Codes.read (t:=fun i => fun p => Sum.inr (Sum.inr p))
    (f:=fun i => fun x : V i => x.2) ⟨fun _ _ h => (h.inr _).inr _⟩
    (shiftOrderFast e f q fs) D (fun _ _ _ => rfl)
  exact ((B.plan.chain hC.plan (orderRaw fa fn fk m) A).pair W.plan).chain
    (Codes.writeFields (E:=E) X e f q fa fs y hp Y).plan (caseOrderFast e f q fa fn fk fs)
    (((FastNat.const S 2).add (fa.add (fn.mul fk))).add D)

end UnitaryQFT.Preprocessing.Wired.Printer
