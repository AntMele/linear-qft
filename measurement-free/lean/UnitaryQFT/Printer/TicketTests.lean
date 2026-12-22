import UnitaryQFT.Printer.TicketRecords

/-! Read the activity flag, the degree and the two boundary bits from each reply. -/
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

theorem yes (fk : FastNat S k) (fv : Fast S v) : Codes S (fun i => yesCode (k i) (v i)) := by
  let V := Layout.cell fk
  unfold yesCode
  apply Codes.weaken
  apply Codes.same
  exact (ticket fk fv).thenDo (Pins.root S _).fst.flag V.order V.width

theorem ticketDegree (fk : FastNat S k) (fp : FastNat S p) (fv : Fast S v) :
    Codes S (fun i => degreeCode (k i) (p i) (v i)) := by
  let V := Layout.cell fk
  let R := Pins.root S (fun i => Lottery.Cell (k i))
  unfold degreeCode
  apply Codes.weaken
  apply Codes.same
  exact (ticket fk fv).thenDo (R.snd.project (orderWord _) fk.succ (liftWidth fk.succ fp))
    V.order V.width

theorem current (k : S → ℕ) (fv : Fast S v) : Codes S (fun i => liveCode (k i) (v i)) := by
  let R := Pins.root S (fun i => Descriptor (k i))
  unfold liveCode
  apply Codes.weaken
  apply Codes.same
  exact R.fst.flag.meet (R.snd.fst.flag.disj
    (Codes.fixed (FastNat.bool (fv.sameIndex (Fast.constant S 0))) _))

theorem ticketSelected (S : Frame) (k : S → ℕ) : Codes S (fun i => selectedCode (k i)) := by
  unfold selectedCode
  apply Codes.same
  exact (Pins.root S (fun i => Descriptor (k i))).fst.flag

theorem ticketCubic (S : Frame) (k : S → ℕ) : Codes S (fun i => cubicCode (k i)) := by
  let R := Pins.root S (fun i => Descriptor (k i))
  unfold cubicCode
  apply Codes.same
  exact R.fst.flag.meet R.snd.fst.flag

theorem activeTickets (fk : FastNat S k) : Codes S (fun i => activeTriple (k i)) := by
  have P (j : Fin 3) := yes fk (Fast.constant S j)
  unfold activeTriple
  apply Codes.weaken
  apply Codes.same
  exact (ticketCubic S k).inv.disj ((P 0).disj ((P 1).disj (P 2)))

theorem largeTicket (fk : FastNat S k) (fd : FastNat S d) (fv : Fast S v) :
    Codes S (fun i => highCode (k i) (d i) (v i)) := by
  let V := Layout.cell fk
  let R := Pins.root S (fun i => Lottery.Cell (k i))
  unfold highCode
  apply Codes.weaken
  apply Codes.same
  exact ((ticket fk fv).thenDo (R.snd.project (orderWord _) fk.succ
    (Codes.ltConst fk.succ fd)) V.order V.width).inv

theorem allowed (fs : FastNat S s) (ft : FastNat S t) (fd : FastNat S d) (fv : Fast S v) :
    Codes S (fun i => permitted (s i) (t i) (d i) (v i)) := by
  let R := Pins.root S (fun i => Line (s i) (t i))
  let V := Layout.header (fs.add ft)
  let Y := (R.snd.snd.idx fv).snd.snd
  unfold permitted
  apply Codes.weaken
  exact Y.fst.flag.inv.meet ((R.snd.fst.project V.order V.width
    (largeTicket (fs.add ft) fd fv)).disj Y.snd.flag)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
