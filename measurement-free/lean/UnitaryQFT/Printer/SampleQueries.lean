import UnitaryQFT.Printer.SampleCounts

/-! Assembling requests puts the index, degree and tag of each slot on its designated wires. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Wired.Order Compact Select
variable {S T U : Frame} {r : T → S}
  {m n k a b g h d s w q p u v : S → ℕ} {c : Compact.Machine} {j : ∀ i, Fin (m i)}
open Unary Sampling Reciprocal Slot
variable {K P : S → ℕ} {i₀ : ∀ i, Fin (K i)}
  {f : ∀ i, Slot.Reader (K i) (p i)} {x : ∀ i, Code (f i) (g i)}

theorem Codes.top (fp : FastNat S p) (j : Fast S i₀) :
    Codes S (fun i => Slot.topCode (p i) (i₀ i)) := by
  have E := Codes.slotHead fp j
  unfold Slot.topCode
  apply Codes.weaken
  apply Codes.same
  exact E.both (Codes.select (orderWord _) fp E (Codes.get fp j)
    (Codes.number _ (.const S 0) fp))

theorem Codes.bottom (fp : FastNat S p) (j : Fast S i₀) :
    Codes S (fun i => Slot.bottomCode (p i) (i₀ i)) := by
  unfold Slot.bottomCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.both _ (Codes.select (orderWord _) fp (Codes.active fp j) (Codes.point fp j)
    (Codes.number _ (.const S 0) fp))
  unfold Codes Code.read
  exact Plans.fromRead (orderTwo _) (.const S 2)
    ⟨fun l _ x => (((j.pull l).pair (x.inl _)).inr _).inr _⟩

theorem Map.rearrange (K p : S → ℕ) :
    Map S (fun i => Slot.rearrange (K i) (p i)) := by
  constructor
  intro T r l j hj
  apply Fast.either hj.snd
  · intro U q s y t he
    simp only [Slot.rearrange,he]
    exact (((hj.fst.pull s).pair (t.inl _)).inl _).inr _
  · intro U q s y t he
    simp only [Slot.rearrange,he]
    apply Fast.either t
    · intro V u v w hw hw'
      simp only [hw']
      exact (((hj.fst.pull (s.comp v)).pair (hw.inr _)).inl _).inr _
    · intro V u v w hw hw'
      simp only [hw']
      exact (((hj.fst.pull (s.comp v)).pair hw).inr _).inr _

theorem Order.requests (K : S → ℕ) (fp : FastNat S p) :
    Order S (fun i => Wired.Order.arr (Digits.cellOrder (p i)) (K i)) :=
  (Order.digit fp).array (A:=fun i => Digits.Cell (p i)) fp.digitWidth K

theorem Codes.ask (fk : FastNat S K) (fp : FastNat S p) :
    Codes S (fun i => Slot.askCode (K i) (p i)) := by
  have E := (orderBool S).join (orderWord p) (.const S 1)
  have D := (FastNat.const S 1).add fp
  have U := E.array (A:=fun i => Bool × Word (p i)) D K
  have V := (Order.singleDigit p).array (A:=fun i => Digits.Digit (p i)) fp.singleDigit K
  unfold Slot.askCode
  apply Codes.map _ (Map.rearrange K p) (U.join V (fk.mul D))
    ((fk.mul D).add (fk.mul fp.singleDigit)) (Order.requests K fp) (fk.mul fp.digitWidth)
  apply Codes.both
  · apply Codes.pre _ _ (Order.pick K fp) (fk.pick fp)
    · exact fun _ _ _ => rfl
    · apply Codes.gather (Indexing.fin fk) E D ((FastNat.const S 73000).mul fp.succ)
      exact fun l _ j => Codes.top (fp.pull l) j
    · exact ⟨fun _ _ x => (x.inl _).inr _⟩
  · apply Codes.pre _ _ (Order.slice K fp) (fk.slice fp)
    · exact fun _ _ _ => rfl
    · apply Codes.gather (Indexing.fin fk) (Order.singleDigit p) fp.singleDigit
        (fp.onCost.add ((FastNat.const S 2100).mul fp.succ))
      exact fun l _ j => Codes.bottom (fp.pull l) j
    · exact ⟨fun _ _ x => (x.inr _).inr _⟩

end UnitaryQFT.Preprocessing.Wired.Printer
