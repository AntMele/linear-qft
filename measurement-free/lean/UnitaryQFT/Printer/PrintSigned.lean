import UnitaryQFT.Printer.FieldSign
import UnitaryQFT.Payloads.Signed

/-! The two control bits flag a discarded term and a negative term in the average. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}


open Payloads

theorem Generates.controlFlags (S : Frame) :
    Generates S (fun _ => 513) (fun _ => Payloads.check) := by
  have B : Generates S (fun _ => 6*1) (fun _ => discardSet) := by
    unfold discardSet
    apply Generates.hide _ (orderBool _) (.const S 1)
    exact Generates.copy (orderBool _) (.const S 1) ⟨fun _ _ h => h.inr _⟩
  have F : Generates S (fun _ => 441*1+65) (fun _ => negativeSet) := by
    unfold negativeSet
    apply Generates.view (Generates.nzSign (.const S 1))
    exact (orderBool S).back
  exact ((F.right _).seq (B.left _)).mono (by intro i; decide)

variable {v : ∀ i, Pos (B i) ≃ Fin (b i)} {w : ∀ i, Pos (D i) ≃ Fin (d i)}
    {t : ∀ i, Plan (D i) ((Bool × Bool) × B i)} {z : ∀ i, Circuit (A i × B i)}

theorem Plans.liftPlan (x : Order S e) (fm : FastNat S m) (q : Order S w) (fd : FastNat S d)
    (u : Plans S g t) :
    Plans S (fun i => 6*m i+(d i+6*d i+g i)) (fun i => Payloads.liftPlan (e i) (w i) (t i)) := by
  unfold Payloads.liftPlan
  apply Plans.pair
  · exact Plans.fromRead x fm ⟨fun _ _ h => (h.inl _).inr _⟩
  apply Plans.chain _ u q fd
  exact Plans.fromRead q fd ⟨fun _ _ h => (h.inr _).inr _⟩

theorem Generates.signed (x : Order S e) (o : Order S v) (q : Order S w)
    (fm : FastNat S m) (fb : FastNat S b) (fd : FastNat S d)
    (u : Plans S g t) (l : Generates S h z) :
    Generates S (fun i => signedCost (m i) (b i) (d i) (g i) (h i))
      (fun i => Payloads.signed (e i) (v i) (w i) (t i) (z i)) := by
  unfold Payloads.signed averageOver signedCost
  apply Generates.mean _ fd
  apply Generates.packRight _ q
  apply Plans.use (Plans.liftPlan x fm q fd u) _
    (x.join ((orderTwo S).join o (.const S 2)) fm) (fm.add ((FastNat.const S 2).add fb))
  apply Generates.view
  · exact (l.right _).seq ((Generates.controlFlags S).left _)
  unfold controlsW
  dsimp only [Equiv.coe_fn_mk]
  sum_addresses

end UnitaryQFT.Preprocessing.Wired.Printer
