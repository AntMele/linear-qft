import UnitaryQFT.Printer.SendJobs

/-! Compute the response bit and its endpoint at each slot, then return the ordered reductions. -/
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

theorem feedReplies (fn : FastNat S n) (p : S → ℕ) (fs : FastNat S s) (ft : FastNat S t) :
    Codes S (fun i => feedCode (n i) (p i) (s i) (t i)) := by
  let V := Packed.grid fs ft
  let K := fs.add ft
  let H := Packed.report K
  let R := Pins.root S (fun i => Rolls (n i) (p i) (s i) (t i))
  let D := (FastNat.const S 6).mul K.succ
  let F := (K.add ((FastNat.const S 6).mul K)).add D
  let Z := ((F.add D).add ((FastNat.const S 277).mul K.succ)).add (.const S 2)
  unfold feedCode
  apply Codes.weaken
  apply Codes.gather (Indexing.fin fn) H.order H.width (F.add (Z.add (.const S (6+6))))
  intro T r l j hj
  apply Codes.same
  apply Codes.both
  · apply Codes.thenDo _ (liftWidth (K.pull l) (K.succ.pull l)) (orderWord _) (K.pull l)
    unfold Codes Code.read
    apply Plans.fromRead (orderWord _) (K.pull l)
    exact ⟨fun z _ x => ((hj.pull z).pair ((V.order.back.on (l.comp z) x).inr _)).inr _⟩
  apply Codes.both
  · apply Codes.plus _ (Codes.number _ (.const T 1) (K.succ.pull l)) (K.succ.pull l)
    apply Codes.thenDo _ (liftWidth (K.pull l) (K.succ.pull l)) (orderWord _) (K.pull l)
    unfold Codes Code.read
    apply Plans.fromRead (orderWord _) (K.pull l)
    exact ⟨fun z _ x => ((hj.pull z).pair ((V.order.back.on (l.comp z) x).inr _)).inr _⟩
  exact (Codes.fixed (Fast.fixed T false) _).both ((R.pull l).idx hj).fst.fst.flag

theorem replyJobs (q : HasGraph S c.net.reader) (fm : FastNat S m) (fp : FastNat S p)
    (tp : Tiny S p) (fs : FastNat S s) (ft : FastNat S t) (fj : FastNat S J) (tj : Tiny S J)
    (hk : ∀ i, s i+t i < p i) (hj : ∀ i, 0 < J i)
    (hm : ∀ i, m i*3 ≤ J i*Select.slots (p i)) :
    Codes S (fun i => Routing.backCode c (hk i) (hj i) (hm i)) := by
  let W := fm.mul (.const S 3)
  let N := FastNat.eventSlots c fj tj fp tp
  let R := Pins.root S (fun i => Task (m i) (Events.slots c (J i) (p i)) (p i) (s i) (t i))
  let L := Layout.key fm fs ft
  let V := Layout.roll N fp fs ft
  let H := (Layout.jobs W fp fs ft).pair (Layout.reports N (fs.add ft))
  have U := R.fst.project L.order L.width (sendJobs fm fp fs ft)
  have Y := R.snd.project V.order V.width (feedReplies N p fs ft)
  unfold Routing.backCode
  apply Codes.weaken
  apply Codes.thenDo (U.both Y) _ H.order H.width
  apply Reduction.gather (c:=c) (Reduction.report (fs.add ft)) q (Packed.job fs ft)
    W fp tp fj tj

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
