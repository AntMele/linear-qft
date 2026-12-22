import UnitaryQFT.Printer.TicketTests
import UnitaryQFT.Printer.GapScan

/-! Check the canonical representation of each selected row and the final value of the scan. -/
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

open Drawing
variable {s t j w₁ : S → ℕ}
open Strips
variable {D₀ : ℕ} {u : ∀ i, Strips.Ready (p i) (s i+t i) (h i) (b i) D₀}
open Routing Events
variable {E : ∀ i, Pos (A i) ≃ Fin (a i)} {F : ∀ i, Pos (B i) ≃ Fin (b i)}
variable {v : S → Fin 3}

namespace Codes

theorem equality (e : Layout S E) : Codes S (fun i => eqCode (E i)) := by
  unfold eqCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.noneSet (Indexing.fin e.width) (.const S (6+6+14))
  intro T r l j hj
  have H := e.order.back.on l hj
  exact (Codes.wire (H.inl _)).xor (Codes.wire (H.inr _))

theorem canonicalBits (fk : FastNat S k) : Codes S (fun i => Routing.canonical (k i)) := by
  let V := Layout.bits fk
  let R := Pins.root S (fun i => Lottery.Bits (k i))
  unfold Routing.canonical
  apply Codes.weaken
  exact ((canonTicket fk).both (R.read V.order V.width)).thenDo (equality V)
    (V.pair V).order (V.pair V).width

theorem keepBits (fk : FastNat S k) : Codes S (fun i => keepCode (k i)) := by
  let R := Pins.root S (fun i => Descriptor (k i))
  let V := Layout.bits fk
  unfold keepCode
  apply Codes.weaken
  apply Codes.same
  exact R.fst.flag.choose (R.snd.project V.order V.width (canonicalBits fk))
    (Codes.fixed (Fast.fixed S true) _)

theorem acceptBits (fm : FastNat S m) (fk : FastNat S k) :
    Codes S (fun i => acceptCode (m i) (k i)) := by
  let V := Layout.header fk
  let R := Pins.root S (fun i => Routing.Rows (m i) (k i))
  unfold acceptCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.every (Indexing.fin fm) (((FastNat.const S 7).mul V.width).add
    ((FastNat.const S 380000).mul (fk.add (.const S 2))))
  intro T r l j hj
  exact ((R.pull l).idx hj).project (V.order.pull l) (V.width.pull l) (keepBits (fk.pull l))

theorem validBits (fm : FastNat S m) (fk : FastNat S k) (fp : FastNat S p) :
    Codes S (fun i => validCode (m i) (k i) (p i)) := by
  let L := Layout.gap fm fp.succ
  let R := Pins.root S (fun i => Events.Coins (m i) (k i) (p i))
  let V := Pins.root S (fun i => Gaps.Result (m i) (p i+1))
  let Y := (Layout.word fp.succ).pair (Layout.flags fm)
  let W := Layout.descriptors fm fk
  have C := R.fst.project L.order L.width (gap fm fp.succ)
  have D := C.thenDo (V.fst.project (orderWord _) fp.succ (isZero fp.succ)) Y.order Y.width
  unfold validCode
  apply Codes.weaken
  apply Codes.same
  exact D.meet ((rawTicketRows fm fk fp).thenDo (acceptBits fm fk) W.order W.width)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
