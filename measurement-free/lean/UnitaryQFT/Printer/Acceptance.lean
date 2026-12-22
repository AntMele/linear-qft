import UnitaryQFT.Printer.LeadingBits

/-! The count of selected rows and the weight of the seed both fit the count register. The final comparison reuses the word printed with the seed. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Encoding.Sparse

namespace Codes

variable {height : ∀ i, Sparse.Key (a i) (n i) (k i) → ℕ}
    {valid : ∀ i, Finset (Sparse.Key (a i) (n i) (k i))}
    {c : ∀ i, Code (rawCount (m:=m i) (height i)) (b i)}
    {v : ∀ i, Code (rawValid (m:=m i) (valid i)) (d i)}

theorem passes (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k) (fm : FastNat S m)
    (u : Codes S c) : Codes S (fun i => Code.passes (c i)) := by
  have B := fm.countWidth
  have T := (u.minus (weightCode fa fn fk fm) B).both (seedWord a n k fm)
  unfold Code.passes
  apply Codes.weaken
  apply Codes.same
  exact (T.thenDo (above fm B) ((orderWord _).join (orderWord _) B) (B.add fm)).inv

theorem accepts (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k) (fm : FastNat S m)
    (w : Codes S v) (u : Codes S c) (h : ∀ i, ∀ x ∈ valid i,
      weight x+2 ≤ height i x ∧ height i x ≤ m i) :
    Codes S (fun i => Code.accepts (v i) (c i) (h i)) := by
  unfold Code.accepts
  apply Codes.weaken
  apply Codes.same
  exact (seedTag S a n k m).meet ((seedClean a fn fk m).meet (w.meet (passes fa fn fk fm u)))

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
