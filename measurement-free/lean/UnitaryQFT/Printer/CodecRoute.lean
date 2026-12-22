import UnitaryQFT.Printer.CodecOrders

/-! Encode and decode the wires before and after the compact routing circuit. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ}
open BitPlans Replicate
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {p w J L : S → ℕ} {l : ∀ i, Codec (A i) (a i)} {x : ∀ i, Codec (B i) (b i)}
    {c : Compact.Machine}


namespace Packed

theorem store (y : Packed S l) (fm : FastNat S m) :
    Codes S (fun i => storeCode (m i) (l i)) := by
  unfold storeCode Codes Code.read
  apply Plans.fromRead (orderRecords fm y.width) (fm.add (fm.mul y.width))
  have V := (Map.refl S (fun i => Fin (m i) × Unit)).sum
    ((Map.refl S (fun i => Fin (m i))).prod y.order.back)
  exact ⟨fun h _ j => (V.on h j).inr _⟩

theorem fetch (y : Packed S l) (fm : FastNat S m) :
    Codes S (fun i => fetchCode (m i) (l i)) := by
  unfold fetchCode Codes Code.read
  apply Plans.fromRead (y.layout fm) (fm.add (fm.mul y.width))
  have V := (Map.refl S (fun i => Fin (m i) × Unit)).sum
    ((Map.refl S (fun i => Fin (m i))).prod y.order.go)
  exact ⟨fun h _ j => (V.on h j).inr _⟩

theorem compress (y : Packed S l) (q : HasGraph S c.net.reader) (fm : FastNat S m)
    (fn : FastNat S n) :
    Codes S (fun i => compressCode c (m i) (n i) (l i)) := by
  let V := fn.size c
  unfold compressCode
  apply Codes.weaken
  exact ((y.store fm).thenDo (q.forward (c:=c) fm fn y.width) (orderRecords fm y.width)
    (fm.add (fm.mul y.width))).thenDo (y.fetch V) (orderRecords V y.width) (V.add (V.mul y.width))

theorem answer (y : Packed S l) (q : HasGraph S c.net.reader) (fm : FastNat S m)
    (fn : FastNat S n) :
    Codes S (fun i => answerCode c (m i) (n i) (l i)) := by
  let V := fn.size c
  unfold answerCode
  apply Codes.weaken
  apply Codes.thenDo _ _ ((Indexing.fin fm).bits y.width) (fm.mul y.width)
  · apply Codes.thenDo _ (q.reverse (c:=c) fm fn y.width)
      ((Indexing.fin fm).flags.join ((Indexing.fin V).bits y.width) fm) (fm.add (V.mul y.width))
    unfold Codes Code.read
    apply Plans.fromRead ((Indexing.fin fm).flags.join ((Indexing.fin V).bits y.width) fm)
      (fm.add (V.mul y.width))
    have L := (Map.refl S (fun i => Fin (m i) × Unit)).sum
      ((Map.refl S (fun i => Fin (c.size (n i)))).prod y.order.back)
    exact ⟨fun h _ j => (L.on h j).inr _⟩
  unfold Codes Code.read
  apply Plans.fromRead ((Order.refl _ _).arr y.order y.width) (fm.mul y.width)
  exact ⟨fun h _ j => (j.fst.pair (y.order.go.on h j.snd)).inr _⟩

end Packed

end UnitaryQFT.Preprocessing.Wired.Printer
