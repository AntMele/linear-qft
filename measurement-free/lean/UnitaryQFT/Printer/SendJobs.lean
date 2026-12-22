import UnitaryQFT.Printer.RowFactors
import UnitaryQFT.Printer.TicketDemand

/-! A request index identifies one row and one of three factors. Both addresses use a single quotient and remainder. -/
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

theorem FastNat.eventSlots (c : Compact.Machine) (fj : FastNat S J) (tj : Tiny S J)
    (fp : FastNat S p) (tp : Tiny S p) : FastNat S (fun i => Events.slots c (J i) (p i)) :=
  ((fj.duplicateHeight fp tp).two (tj.duplicateHeight tp)).size c

namespace Codes

theorem jobAt {j : ∀ i, Request (m i)} (fs : FastNat S s) (ft : FastNat S t)
    (fp : FastNat S p) (hj : Fast S j) :
    Codes S (fun i => Routing.atCode (s i) (t i) (p i) (j i)) := by
  let V := Layout.header (fs.add ft)
  let H := Packed.grid fs ft
  let R := Pins.root S (fun i => Routing.Key (m i) (s i) (t i))
  have K := (orderFinProd m (.const S 3)).back.app hj
  unfold Routing.atCode
  apply Codes.weaken
  exact ((R.snd.idx K.fst).project V.order V.width (ticketDegree (fs.add ft) fp K.snd)).both
    (((R.fst.idx K.fst).read H.order H.width).both
      (Codes.fixed (FastNat.bool (K.snd.sameIndex (Fast.constant S 2))) _))

theorem sendJobs (fm : FastNat S m) (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Codes S (fun i => sendCode (m i) (p i) (s i) (t i)) := by
  let V := (Layout.word fp).pair (Packed.job fs ft).pins
  let I := Indexing.fin (fm.mul (.const S 3))
  unfold sendCode
  apply Codes.weaken
  apply Codes.both
  · apply Codes.vector I (.const S 6)
    exact fun _ _ _ => Codes.fixed (Fast.fixed _ true) _
  apply Codes.gather I V.order V.width
    ((FastNat.const S 42000).mul ((fp.add (fs.add ft)).add (.const S 2)))
  intro T r l j hj
  exact jobAt (fs.pull l) (ft.pull l) (fp.pull l) hj

theorem assignJobs (q : HasGraph S c.net.reader) (fm : FastNat S m) (fp : FastNat S p)
    (tp : Tiny S p) (fs : FastNat S s) (ft : FastNat S t) (fj : FastNat S J) (tj : Tiny S J)
    (hk : ∀ i, s i+t i < p i) (hj : ∀ i, 0 < J i)
    (hm : ∀ i, m i*3 ≤ J i*Select.slots (p i)) :
    Codes S (fun i => assignCode c (hk i) (hj i) (hm i)) := by
  let W := fm.mul (.const S 3)
  let V := Layout.jobs W fp fs ft
  unfold assignCode
  apply Codes.weaken
  apply Codes.thenDo (sendJobs fm fp fs ft) _ V.order V.width
  apply Packed.replicate (c:=c) (Packed.job fs ft) q W fp tp fj tj

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
