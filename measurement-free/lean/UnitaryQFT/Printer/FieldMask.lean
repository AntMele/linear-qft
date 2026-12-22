import UnitaryQFT.Printer.FieldOrders

/-! The row mask and the controlled choice use only projections, bit tests and Boolean gates. -/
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


theorem rowOrderFast (e : Indexing S u) (fs : FastNat S s) :
    Order S (fun i => Payloads.rowOrder (u i) (s i)) :=
  (orderBool S).join ((orderLine fs).join (e.flags.join (e.bits fs) e.count) fs) (.const S 1)

theorem switchOrderFast (e : Indexing S u) :
    Order S (fun i => Payloads.switchOrder (u i)) :=
  (orderBool S).join (e.flags.join e.flags e.count) (.const S 1)

macro "bit_field" x:ident : tactic =>
  `(tactic| (apply Codes.wire
             repeat' first | exact $x | apply Fast.inl | apply Fast.inr
                           | apply Fast.pair | exact Fast.trivial _
                           | exact Fast.fst $x | exact Fast.snd $x))

namespace Codes

theorem maskCode (e : Indexing S u) (fs : FastNat S s) :
    Codes S (fun i => Payloads.maskCode (u i) (s i)) := by
  let V := e.prod (Indexing.fin fs)
  unfold Payloads.maskCode
  apply Codes.weaken
  apply Codes.map _ _ V.flags V.count (e.bits fs) (e.count.mul fs)
  · exact fun i y j => congrFun ((bitsEquiv _).apply_symm_apply _) j.2
  · apply Codes.vector V (.const S 161)
    intro T r l j hj
    apply Codes.meet
    · apply Codes.meet
      · apply Codes.meet
        · bit_field hj
        bit_field hj
      apply Codes.inv
      bit_field hj
    bit_field hj
  exact ⟨fun _ _ h => (h.pair (Fast.trivial _)).inr _⟩

theorem switchCode (e : Indexing S u) : Codes S (fun i => Payloads.switchCode (u i)) := by
  unfold Payloads.switchCode
  apply Codes.same
  apply Codes.vector e (.const S 221)
  intro T r l j hj
  apply Codes.choose
  · bit_field hj
  · bit_field hj
  bit_field hj

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
