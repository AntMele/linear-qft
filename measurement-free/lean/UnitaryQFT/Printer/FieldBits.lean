import UnitaryQFT.Printer.FieldOrders

/-! Read the designated bit across all rows by expanding its index into indicators. -/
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


namespace Codes

theorem decodeIndex (fa : FastNat S a) (fs : FastNat S s) :
    Codes S (fun i => Payloads.decodeIndex (a i) (s i)) := by
  unfold Payloads.decodeIndex
  apply Codes.vector (Indexing.fin fs) ((FastNat.const S 68100).mul fa.succ)
  intro T r l j hj
  exact eqConst (fa.pull l) hj.val

theorem keepCode (fs : FastNat S s) (fa : FastNat S a) :
    Codes S (fun i => Payloads.keepCode (s i) (a i)) := by
  unfold Payloads.keepCode
  apply Codes.vector (Indexing.fin fs) (((FastNat.const S 34000).mul fa.succ).add (.const S 20))
  intro T r l j hj
  apply Codes.same
  exact (ltConst (fa.pull l) ((fs.pull l).sub hj.val.succ)).inv

theorem selected (e : Indexing S u) (fs : FastNat S s) :
    Codes S (fun i => Payloads.selected (u i) (s i)) := by
  unfold Payloads.selected
  apply Codes.weaken
  apply Codes.vector e (((fs.mul (.const S (9*71+34288))).add (.const S 34100)).add (.const S 20))
  intro T r l j hj
  apply Codes.same
  apply Codes.inv
  apply Codes.every (Indexing.fin (fs.pull l)) (.const T 71)
  intro U r' v k hk
  apply Codes.inv
  apply Codes.meet
  · apply Codes.wire; exact (hk.pair (.trivial _)).inl _
  apply Codes.wire
  apply Fast.inr
  apply Fast.pair (hj.pull v)
  exact Fast.byValue ((fs.pull (l.comp v)).sub hk.val.succ)

theorem readLevel (e : Indexing S u) (fa : FastNat S a) (fs : FastNat S s) :
    Codes S (fun i => Payloads.readLevel (u i) (a i) (s i)) := by
  unfold Payloads.readLevel
  apply Codes.weaken
  apply Codes.thenDo _ (selected e fs) ((orderLine fs).join (e.bits fs) fs)
    (fs.add (e.count.mul fs))
  apply Codes.both
  · apply Codes.pre (decodeIndex fa fs) _ (orderWord _) fa
    · exact fun _ _ _ => rfl
    exact ⟨fun _ _ h => (h.inl _).inr _⟩
  unfold Codes Code.read
  apply Plans.fromRead (e.bits fs) (e.count.mul fs)
  exact ⟨fun _ _ h => (h.inr _).inr _⟩

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
