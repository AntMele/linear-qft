import UnitaryQFT.Printer.FlagGroups

/-! A two-bit tag, the term index, the group flags and the comparison word occupy consecutive intervals. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Encoding.Sparse

theorem orderRaw (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k) (m : S → ℕ) :
    Order S (fun i => Code.rawOrder (a i) (n i) (k i) (m i)) :=
  (orderWord _).join ((orderWord a).join ((orderFlagRows fn fk).join
    (orderWord m) (fn.mul ((FastNat.const S 1).add fk))) fa) (.const S 2)

theorem orderSelection (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k) :
    Order S (fun i => Code.selectionOrder (a i) (n i) (k i)) :=
  (orderTwo S).join ((orderWord a).join (orderPanel fn fk) fa) (.const S 2)

namespace Codes

theorem seedTag (S : Frame) (a n k m : S → ℕ) :
    Codes S (fun i => Code.seedTag (a i) (n i) (k i) (m i)) := by
  unfold Code.seedTag
  apply Codes.weaken
  apply Codes.same
  apply Codes.pre (leConst (.const S 2) (.const S 0)) _ (orderWord _) (.const S 2)
  exact ⟨fun _ _ h => (h.inl _).inr _⟩

theorem seedIndex (fa : FastNat S a) (n k m : S → ℕ) :
    Codes S (fun i => Code.seedIndex (a i) (n i) (k i) (m i)) := by
  unfold Codes Code.seedIndex
  apply Plans.fromRead (orderWord _) fa
  exact ⟨fun _ _ h => ((h.inl _).inr _).inr _⟩

theorem seedWord (a n k : S → ℕ) (fm : FastNat S m) :
    Codes S (fun i => Code.seedWord (a i) (n i) (k i) (m i)) := by
  unfold Codes Code.seedWord
  apply Plans.fromRead (orderWord _) fm
  exact ⟨fun _ _ h => (((h.inr _).inr _).inr _).inr _⟩

theorem seedGroups (a : S → ℕ) (fn : FastNat S n) (fk : FastNat S k) (m : S → ℕ) :
    Codes S (fun i => Code.seedGroups (a i) (n i) (k i) (m i)) := by
  unfold Code.seedGroups
  apply Codes.weaken
  apply Codes.pre (groups fn fk) _ (orderFlagRows fn fk) (fn.mul ((FastNat.const S 1).add fk))
  · exact fun _ _ _ => rfl
  exact ⟨fun _ _ h => (((h.inl _).inr _).inr _).inr _⟩

theorem seedClean (a : S → ℕ) (fn : FastNat S n) (fk : FastNat S k) (m : S → ℕ) :
    Codes S (fun i => Code.seedClean (a i) (n i) (k i) (m i)) := by
  unfold Code.seedClean
  apply Codes.weaken
  apply Codes.pre (validGroups fn fk) _ (orderFlagRows fn fk) (fn.mul ((FastNat.const S 1).add fk))
  · exact fun _ _ _ => rfl
  exact ⟨fun _ _ h => (((h.inl _).inr _).inr _).inr _⟩

theorem occupiedGroups (fn : FastNat S n) (fk : FastNat S k) :
    Codes S (fun i => Code.occupiedGroups (n i) (k i)) := by
  unfold Code.occupiedGroups
  apply Codes.weaken
  apply vector (Indexing.fin fn) (((FastNat.const S 7).mul fk).add ((FastNat.const S 34120).mul fk.succ))
  intro T r l j hj
  apply Codes.pre (nonblank (fk.pull l)) _ (orderLine (fk.pull l)) (fk.pull l)
  exact ⟨fun h _ p => ((hj.pull h).pair p).inr _⟩

theorem exponentCode (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k) (fd : FastNat S d) :
    Codes S (fun i => Code.exponentCode (a i) (n i) (k i) (d i)) := by
  unfold Code.exponentCode
  apply Codes.weaken
  apply Codes.same
  exact (constant _ fd (fa.add fn)).plus
    ((occupiedGroups fn fk).thenDo (weighted (Indexing.fin fn) fd fk) (orderLine fn) fn) fd

theorem weightCode (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k) (fm : FastNat S m) :
    Codes S (fun i => Code.weightCode (a i) (n i) (k i) (m i)) := by
  unfold Code.weightCode
  apply Codes.weaken
  exact (seedGroups a fn fk m).thenDo (exponentCode fa fn fk fm.countWidth) (orderPanel fn fk) (fn.mul fk)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
