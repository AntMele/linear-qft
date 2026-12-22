import UnitaryQFT.Printer.SampleReply

/-! Computing the two tests and arranging the selected part of the random draw. -/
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

theorem FastNat.coin (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => coinWidth (p i)) :=
  (FastNat.const S 6).add (fp.reserve tp)

theorem FastNat.source (fk : FastNat S K) (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => sourceWidth (K i) (p i)) := (fk.query fp).add (fp.coin tp)

theorem FastNat.draw (fk : FastNat S K) (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => drawWidth (K i) (p i)) :=
  (FastNat.const S 6).add (fp.add ((fk.mul fp).add ((fk.mul fp).add
    ((fk.mul fp.singleDigit).add (fp.coin tp)))))

theorem Order.source (fk : FastNat S K) (fp : FastNat S p) :
    Order S (fun i => sourceOrder (K i) (p i)) :=
  (Order.query fk fp).join (Order.coin S p) (fk.query fp)

theorem Order.draw (fk : FastNat S K) (fp : FastNat S p) :
    Order S (fun i => drawOrder (K i) (p i)) := by
  have E := Order.words K fp
  have D := (Order.singleDigit p).array (A:=fun i => Digits.Digit (p i)) fp.singleDigit K
  exact (orderWord _).join ((orderWord _).join
    (E.join (E.join (D.join (Order.coin S p) (fk.mul fp.singleDigit)) (fk.mul fp))
      (fk.mul fp)) fp) (.const S 6)

theorem Codes.check (fm : FastNat S m) (fk : FastNat S K) (fp : FastNat S p) :
    Codes S (fun i => Slot.checkCode (m i) (K i) (p i)) := by
  unfold Slot.checkCode
  apply Codes.both
  · apply Codes.pre (Codes.isZero (.const S 6)) _ (orderWord _) (.const S 6)
    · exact fun _ _ _ => rfl
    · exact ⟨fun _ _ x => (x.inl _).inr _⟩
  · apply Codes.pre (Codes.sorted fm fk fp) _ (Order.pick K fp) (fk.pick fp)
    exact Map.elim ⟨fun _ _ x => ((x.inl _).inr _).inr _⟩
      ⟨fun _ _ x => (((x.inl _).inr _).inr _).inr _⟩

theorem Codes.choice (fm : FastNat S m) (fk : FastNat S K) (fp : FastNat S p)
    (tp : Tiny S p) : Codes S (fun i => Slot.choiceCode (m i) (K i) (p i)) := by
  have W : Map S (fun i => Slot.rowRead (K i) (p i)) :=
    Map.elim ⟨fun _ _ x => ((x.inl _).inr _).inr _⟩
      ⟨fun _ _ x => ((((x.inl _).inr _).inr _).inr _).inr _⟩
  have E := Order.pick K fp
  have V := fk.pick fp
  unfold Slot.choiceCode
  apply Codes.both (Codes.check fm fk fp)
  apply Codes.both
  · apply Codes.both (Codes.read W E V (fun i => Slot.stream_reads _ _))
    apply Codes.both ((Codes.required fk fp).pre W E V (fun i => Slot.stream_reads _ _))
    unfold Codes Code.read
    exact Plans.fromRead ((Order.singleDigit p).array (A:=fun i => Digits.Digit (p i))
      fp.singleDigit K) (fk.mul fp.singleDigit)
      ⟨fun _ _ x => (((((x.inl _).inr _).inr _).inr _).inr _).inr _⟩
  · unfold Codes Code.read
    exact Plans.fromRead (Order.coin S p) (fp.coin tp)
      ⟨fun _ _ x => (((((x.inr _).inr _).inr _).inr _).inr _).inr _⟩

end UnitaryQFT.Preprocessing.Wired.Printer
