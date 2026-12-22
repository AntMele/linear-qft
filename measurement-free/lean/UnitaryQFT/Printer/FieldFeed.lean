import UnitaryQFT.Printer.FieldBits
import UnitaryQFT.Printer.FieldSign
import UnitaryQFT.Payloads.Shifts

/-! The four inputs to the sign computation come from three columns and one level. -/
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


namespace Codes

theorem feed (X : Map S (fun i => (E i).toFun)) (e : Indexing S u) (q : Indexing S z)
    (fa : FastNat S a) (fs : FastNat S s) :
    Codes S (fun i => Payloads.feed (O:=J i) (a:=a i) (s:=s i) (E i) (u i) (z i)) := by
  unfold Payloads.feed
  apply Codes.weaken
  apply Codes.both (columnCode (E:=E) X e (Map.inl _ _ _) J a s)
  apply Codes.both (columnCode (E:=E) X q
    (field:=fun _ j => Sum.inr (.inr (.inl j))) ⟨fun _ _ h => ((h.inl _).inr _).inr _⟩ J a s)
  apply Codes.both (columnCode (E:=E) X q
    (field:=fun _ j => Sum.inr (.inr (.inr j))) ⟨fun _ _ h => ((h.inr _).inr _).inr _⟩ J a s)
  apply Codes.pre (readLevel q fa fs) _ ((orderWord a).join (q.bits fs) fa)
    (fa.add (q.count.mul fs))
  sum_addresses

theorem switchBits (X : Map S (fun i => (E i).toFun)) (e : Indexing S u) (q : Indexing S z)
    (fa : FastNat S a) (fs : FastNat S s) (w : Flows S none (fun _ => 1) d net)
    (hp : ∀ i, (net i).Prints (N i) (d i)) :
    Codes S (fun i => Payloads.switchBits (O:=J i) (a:=a i) (s:=s i) (E i) (u i) (z i) (hp i)) := by
  unfold Payloads.switchBits
  apply Codes.both (rejectCode S a s n k)
  apply Codes.meet (enableCode fa fs n k)
  exact (feed (E:=E) X e q fa fs).thenDo (signCode e q w hp) (fieldOrderFast e q)
    (e.count.add (q.count.add (q.count.add q.count)))

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
