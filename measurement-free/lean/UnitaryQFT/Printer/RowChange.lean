import UnitaryQFT.Printer.RowSlots
import UnitaryQFT.Printer.PrintSignal
import UnitaryQFT.Pivots.Change

/-! The row update reads the announced positions and replaces the designated entries. -/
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
variable {π : ∀ i, Pivots.Route (I i) (J i) (d i)}
    {o : ∀ i, I i} {j' : ∀ i, J i} {k' : ∀ i, Fin (d i)}
    {φ : ∀ i, (J i → Bool) → I i → Bool} {z₀ : ∀ i, Code (φ i) (b i)}


namespace Slots

theorem repair (y : Slots S π) (e : Indexing S u) :
    Codes S (fun i => (π i).repairCode (u i)) := by
  unfold Pivots.Route.repairCode
  apply Codes.vector e (.const S 91)
  intro T r l j hj
  have H := hj.pair (Fast.trivial T)
  have L := (y.send.on l hj).pair (Fast.trivial T)
  unfold Pivots.Route.repairEntry
  apply Codes.xor
  · apply Codes.wire; exact (H.inr _).inr _
  apply Codes.meet
  · apply Codes.wire; exact (H.inl _).inl _
  apply Codes.xor
  · apply Codes.wire; exact (L.inl _).inr _
  apply Codes.wire; exact (L.inr _).inl _

theorem change {A : ∀ i, Matrix (I i) (J i) ℤ} {w₁ w₂ : ∀ i, Net (J i) (I i)}
    (y : Slots S π) (e : Indexing S u) (f : Indexing S v)
    (l : Flows S none (fun _ => 1) a w₁) (q : Flows S none (fun _ => 1) g w₂)
    (hc : ∀ i, (w₁ i).Prints (A i) (a i))
    (ht : ∀ i, (w₂ i).Prints (repeatRows (π i).send) (g i)) (z : Codes S z₀) :
    Codes S (fun i => (π i).makeChange (v i) (u i) (hc i) (ht i) (z₀ i)) := by
  have E := e.flags.join f.flags e.count
  have F := f.flags.join e.flags f.count
  have h := e.count.add f.count
  have k := f.count.add e.count
  unfold Pivots.Route.makeChange
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo _ (y.repair e) (E.join F h) (h.add k)
  apply Codes.both
  · apply Codes.both
    · apply Codes.pre (z.thenDo (y.chosen e) e.flags e.count) _ f.flags f.count
      exact ⟨fun _ _ h => (h.inl _).inr _⟩
    apply Codes.pre (Codes.signal f e l q hc ht) _ F k
    exact (show Map S (fun i => fun j : Pos (J i → Bool) =>
      (Sum.inr (Sum.inl j) : Bool ⊕ Pos (Route.Request (J i) (I i)))) from
      ⟨fun _ _ h => (h.inl _).inr _⟩).elim ⟨fun _ _ h => ((h.inr _).inr _).inr _⟩
  apply Codes.read _ F k
  exact ⟨fun _ _ h => (h.inr _).inr _⟩

end Slots

end UnitaryQFT.Preprocessing.Wired.Printer
