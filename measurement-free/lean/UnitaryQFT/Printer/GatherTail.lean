import UnitaryQFT.Printer.GatherPins

/-! The last unpaired row goes back to its original position through the same address map. -/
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

open Gather
variable {R : ∀ i, Reducer (B i)}
    {C : ∀ i, Code (fun z : B i × B i => (R i).join z.1 z.2) (g i)}


namespace Reduction

theorem back (y : Reduction S R x C) (q : HasGraph S c.net.reader)
    (fm : FastNat S m) (fn : FastNat S n) :
    Codes S (fun i => backCode (R i) c (x i) (m i) (n i)) := by
  let V := y.codec
  unfold backCode
  apply Codes.weaken
  apply Codes.thenDo _ (y.trim fm) ((Indexing.fin fm).flags.join (V.arr m) fm)
    (fm.add (fm.mul V.width))
  apply Codes.both _ (V.answer (c:=c) q fm fn)
  unfold Codes Code.read
  apply Plans.fromRead (Indexing.fin fm).flags fm
  sum_addresses

theorem base (y : Reduction S R x C) (q : HasGraph S c.net.reader) (L : Packed S l)
    (fm : FastNat S m) (fp : FastNat S p) (hp : ∀ i, 0 < p i) :
    Codes S (fun i => baseCode (R i) c (l i) (x i) (m i) (p i)) := by
  let V := y.codec
  let N := FastNat.const S (c.size 1)
  unfold baseCode
  apply Codes.weaken
  apply Codes.thenDo _ (y.back (c:=c) q fm (.const S 1))
    ((Indexing.fin fm).flags.join (V.arr _) fm) (fm.add (N.mul V.width))
  apply Codes.both
  · apply Codes.pre (L.marks fm fp (L.odd fm fp hp)) _ (L.pinOrder fm fp) (L.pitch fm fp)
    · exact fun _ _ _ => rfl
    sum_addresses
  unfold Codes Code.read
  apply Plans.fromRead (V.arr _) (N.mul V.width)
  sum_addresses

theorem tail (y : Reduction S R x C) (L : Packed S l)
    (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p) (hp : ∀ i, 0 < p i) :
    Codes S (fun i => tailCode (R i) (l i) (x i) (m i) (n i) (p i)) := by
  let V := y.codec
  unfold tailCode
  apply Codes.weaken
  apply Codes.thenDo _ (y.trim fm)
    ((Indexing.fin fm).flags.join (V.arr m) fm) (fm.add (fm.mul V.width))
  apply Codes.both
  · apply Codes.pre (L.marks fm fp (L.odd fm fp hp)) _ (L.pinOrder fm fp) (L.pitch fm fp)
    · exact fun _ _ _ => rfl
    sum_addresses
  unfold Codes Code.read
  apply Plans.fromRead (V.arr m) (fm.mul V.width)
  exact ⟨fun h _ j => ((((Map.place fm fn).on h (j.fst.inl _)).pair j.snd).inr _).inr _⟩

end Reduction

end UnitaryQFT.Preprocessing.Wired.Printer
