import UnitaryQFT.Printer.SampleSum

/-! Register widths and index maps for the sample and its list of requests. -/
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

theorem FastNat.pick (fk : FastNat S K) (fp : FastNat S p) :
    FastNat S (fun i => Slot.pickWidth (K i) (p i)) := fp.add (fk.mul fp)

theorem FastNat.singleDigit (fp : FastNat S p) :
    FastNat S (fun i => Slot.digitWidth (p i)) := (FastNat.const S 2).add fp

theorem FastNat.slice (fk : FastNat S K) (fp : FastNat S p) :
    FastNat S (fun i => Slot.sliceWidth (K i) (p i)) :=
  fp.slotWidth.add (fk.mul fp.singleDigit)

theorem FastNat.query (fk : FastNat S K) (fp : FastNat S p) :
    FastNat S (fun i => Slot.queryWidth (K i) (p i)) := (fk.pick fp).add (fk.slice fp)

theorem Order.pick (K : S → ℕ) (fp : FastNat S p) :
    Order S (fun i => Slot.pickOrder (K i) (p i)) :=
  (orderWord _).join (Order.words K fp) fp

theorem Order.singleDigit (p : S → ℕ) : Order S (fun i => Slot.digitOrder (p i)) :=
  (orderTwo S).join (orderWord p) (.const S 2)

theorem Order.slice (K : S → ℕ) (fp : FastNat S p) :
    Order S (fun i => Slot.sliceOrder (K i) (p i)) :=
  (orderWord _).join ((Order.singleDigit p).array (A:=fun i => Digits.Digit (p i))
    fp.singleDigit K) fp.slotWidth

theorem Order.query (fk : FastNat S K) (fp : FastNat S p) :
    Order S (fun i => Slot.queryOrder (K i) (p i)) :=
  (Order.pick K fp).join (Order.slice K fp) (fk.pick fp)

end UnitaryQFT.Preprocessing.Wired.Printer
