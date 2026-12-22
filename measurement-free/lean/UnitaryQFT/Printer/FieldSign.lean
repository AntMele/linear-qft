import UnitaryQFT.Printer.FieldMask
import UnitaryQFT.Printer.BinaryPlan

/-! The sign circuit reads the parity of the entry bits after one binary encoder pass. -/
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


theorem fieldOrderFast (e : Indexing S u) (f : Indexing S v) :
    Order S (fun i => Payloads.fieldOrder (u i) (v i)) :=
  e.flags.join (f.flags.join (f.flags.join f.flags f.count) f.count) e.count

namespace Codes

theorem parityCode (e : Indexing S u) :
    Codes S (fun i => Payloads.parityCode (u i)) := by
  unfold Payloads.parityCode
  apply Codes.weaken
  exact ((count e (.const S 1)).thenDo (topBit (.constant S (0:Fin 1)))
    (orderWord _) (.const S 1)).inv

theorem entries (e : Indexing S u) : Codes S (fun i => Payloads.entries (u i)) := by
  unfold Payloads.entries
  apply Codes.vector e (.const S 208)
  intro T r l j hj
  apply Codes.weaken
  apply Codes.xor
  · apply Codes.meet
    · bit_field hj
    apply Codes.inv; bit_field hj
  apply Codes.meet
  · bit_field hj
  apply Codes.meet
  · apply Codes.inv; bit_field hj
  bit_field hj

theorem negateEntries (e : Indexing S u) : Codes S (fun i => Payloads.negateEntries (u i)) := by
  unfold Payloads.negateEntries
  apply Codes.weaken
  exact (entries e).thenDo (parityCode e) e.flags e.count

theorem signCode (e : Indexing S u) (f : Indexing S v)
    (q : Flows S none (fun _ => 1) d c) (hc : ∀ i, (c i).Prints (M i) (d i)) :
    Codes S (fun i => Payloads.signCode (u i) (v i) (hc i)) := by
  let L := f.count.add (f.count.add f.count)
  unfold Payloads.signCode
  apply Codes.weaken
  apply Codes.thenDo _ (negateEntries f) (fieldOrderFast f f) (f.count.add L)
  apply Codes.both
  · apply Codes.pre (binary e f q (by decide) hc) _ e.flags e.count
    · exact fun _ _ _ => rfl
    exact ⟨fun _ _ h => (h.inl _).inr _⟩
  unfold Codes Code.read
  apply Plans.fromRead (f.flags.join (f.flags.join f.flags f.count) f.count) L
  exact ⟨fun _ _ h => (h.inr _).inr _⟩

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
