import UnitaryQFT.Printer.InvoiceTerms
import UnitaryQFT.Printer.ReceiveJobs
import UnitaryQFT.Printer.UnaryPrefix

/-! Compute the cost of the selected rows, check the available bits and combine the replies. -/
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

theorem charge (fp : FastNat S p) (tp : Tiny S p) :
    Codes S (fun i => chargeCode (p i)) := by
  let W := fp.counter
  let B := fp.add (.const S 2)
  let H := tp.add (Tiny.const S 2)
  let R := Pins.root S (fun i => Counters (p i))
  let V := (FastNat.const S 3).mul (fp.two tp)
  let D := (Layout.word B).pair (Layout.word (B.two H))
  have L := R.fst.word W
  have K := R.snd.fst.word W
  have A := (K.earlier L W).inv.meet (K.thenDo (leConst W V) (orderWord _) W)
  have Y := (K.minus L W).thenDo (liftWidth W B) (orderWord _) W
  have Z := R.snd.snd.project (orderWord _) V (liftWidth V (B.two H))
  unfold chargeCode
  apply Codes.weaken
  apply Codes.same
  exact A.meet ((Y.both Z).thenDo (prefixZero B H) D.order D.width)

theorem counters (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p)
    (tp : Tiny S p) (fs : FastNat S s) (ft : FastNat S t) (fb : FastNat S b) :
    Codes S (fun i => countersCode (m i) (n i) (p i) (s i) (t i) (b i)) := by
  let R := Pins.root S (fun i => Invoice (m i) (n i) (p i) (s i) (t i))
  let V := Layout.descriptors fm (fs.add ft)
  let L := Layout.ledger fn fp fs ft
  have A := R.fst.project V.order V.width (surcharge fm (fs.add ft) fp)
  have Q : Codes S (fun i => totalDraws (n i) (p i) (s i) (t i)) := by
    unfold totalDraws
    apply countSlots fn fp s t (drawCount fp)
  have U : Codes S (fun i => totalPrice (n i) (p i) (s i) (t i) (b i)) := by
    unfold totalPrice
    apply countSlots fn fp s t (slotPrice (fs.add ft) fp fb)
  unfold countersCode
  apply Codes.weaken
  apply Codes.same
  exact ((R.snd.fst.project L.order L.width Q).plus A fp.counter).both
    ((R.snd.fst.project L.order L.width U).both (R.snd.snd.word (Layout.pad fp tp).width))

theorem invoice (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p)
    (tp : Tiny S p) (fs : FastNat S s) (ft : FastNat S t) (fb : FastNat S b)
    (hk : ∀ i, s i+t i < p i) (hm : ∀ i, m i ≤ 2^p i)
    (hn : ∀ i, n i ≤ 2^(2*p i)) (hb : ∀ i, b i ≤ p i) :
    Codes S (fun i => Routing.checkCode (hk i) (hm i) (hn i) (hb i)) := by
  let V := Layout.counters fp tp
  unfold Routing.checkCode
  apply Codes.weaken
  apply Codes.same
  exact (counters fm fn fp tp fs ft fb).thenDo (charge fp tp) V.order V.width

theorem dispatch {f : ∀ i, Routing.Fits c (J i) (m i) (p i) (s i) (t i)}
    (q : HasGraph S c.net.reader) (fm : FastNat S m) (fp : FastNat S p)
    (tp : Tiny S p) (fs : FastNat S s) (ft : FastNat S t) (fj : FastNat S J) (tj : Tiny S J) :
    Codes S (fun i => bundleCode (f i)) := by
  let N := FastNat.eventSlots c fj tj fp tp
  let R := Pins.root S (fun i => Routing.Run (m i) (Events.slots c (J i) (p i)) (p i) (s i) (t i))
  let L := Layout.key fm fs ft
  let E := Layout.task fm N fp fs ft
  let H := Layout.descriptors fm (fs.add ft)
  let V := Layout.roll N fp fs ft
  have P := replyJobs (c:=c) q fm fp tp fs ft fj tj
    (fun i => (f i).grid) (fun i => (f i).positive) (fun i => (f i).count)
  have U := assignJobs (c:=c) q fm fp tp fs ft fj tj
    (fun i => (f i).grid) (fun i => (f i).positive) (fun i => (f i).count)
  unfold bundleCode
  apply Codes.weaken
  exact ((R.fst.fst.read L.order L.width).both (R.fst.project E.order E.width P)).both
    ((R.fst.fst.snd.read H.order H.width).both (((R.fst.fst.project L.order L.width U).both
      (R.fst.snd.read V.order V.width)).both (R.snd.word (Layout.pad fp tp).width)))

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
