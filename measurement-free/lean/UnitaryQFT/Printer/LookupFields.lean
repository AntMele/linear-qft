import UnitaryQFT.Printer.LongWord
import UnitaryQFT.Digits.Linear

/-! Printing the three tag bits, degree and bit position for each record. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Wired.Order Compact Select
variable {S T U : Frame} {r : T → S}
  {m n k a b g h d s w q p u v : S → ℕ} {c : Compact.Machine} {j : ∀ i, Fin (m i)}
open Digits
variable {t : S → Digits.Data} {b₀ : S → ℕ}

theorem Order.digit (f : FastNat S p) : Order S (fun i => cellOrder (p i)) :=
  (orderBool S).join ((orderWord p).join ((orderTwo S).join (orderWord p)
    (.const S 2)) f) (.const S 1)

theorem FastNat.digitWidth (f : FastNat S p) :
    FastNat S (fun i => 1+(p i+(2+p i))) :=
  (FastNat.const S 1).add (f.add ((FastNat.const S 2).add f))

theorem FastNat.tagWidth (fa : FastNat S a) (fb : FastNat S b) :
    FastNat S (fun i => 3+(a i+b i)) :=
  (FastNat.const S 3).add (fa.add fb)

theorem Tiny.tagWidth (ta : Tiny S a) (tb : Tiny S b) :
    Tiny S (fun i => 3+(a i+b i)) :=
  (Tiny.const S 3).add (ta.add tb)

namespace Codes

theorem degree (f : FastNat S p) : Codes S (fun i => Digits.degree (p i)) := by
  unfold Codes Digits.degree Code.read
  exact Plans.fromRead (orderWord _) f ⟨fun _ _ x => ((x.inl _).inr _).inr _⟩

theorem location (f : FastNat S p) : Codes S (fun i => Digits.location (p i)) := by
  unfold Codes Digits.location Code.read
  exact Plans.fromRead (orderWord _) f ⟨fun _ _ x => (((x.inr _).inr _).inr _).inr _⟩

theorem head (p : S → ℕ) : Codes S (fun i => Digits.isHead (p i)) := by
  unfold Codes Digits.isHead Code.read
  exact Plans.fromRead (orderBool _) (.const S 1)
    ⟨fun _ _ _ => ((Fast.trivial _).inl _).inr _⟩

theorem header (p : S → ℕ) : Codes S (fun i => Digits.hdr (p i)) := by
  unfold Codes Digits.hdr Code.read
  apply Plans.fromRead (orderWord _) (.const S 3)
  constructor
  intro T r l j hj
  apply Fast.branch (P:=fun i => (j i).val = 0) (hj.val.eq (.const T 0))
  · intro U x s h
    simp only [h,if_true]
    exact (((((Fast.trivial _).inr _).inl _).inr _).inr _).inr _
  · intro U x s h
    simp only [h,↓reduceIte]
    apply Fast.branch (P:=fun i => (j (x i)).val = 1) ((hj.val.pull s).eq (.const U 1))
    · intro V y z e
      simp only [e,if_true]
      exact (((((Fast.trivial _).inl _).inl _).inr _).inr _).inr _
    · intro V y z e
      simp only [e,↓reduceIte]
      exact ((Fast.trivial _).inl _).inr _

theorem payload (f : FastNat S p) (fa : FastNat S a) (fb : FastNat S b) :
    Codes S (fun i => payloadCode (p i) (a i) (b i)) := by
  have E := orderWord p
  have W := fa.add fb
  have F := (Codes.degree f).map (Map.resize f a) E f (orderWord a) fa (fun _ => widened _ _)
  have G := (Codes.location f).map (Map.resize f b) E f (orderWord b) fb (fun _ => widened _ _)
  have J := (F.both G).map (Map.joinLines a fb) ((orderWord a).join (orderWord b) fa)
    W (orderWord _) W (fun _ => read_join _ _)
  unfold payloadCode
  apply Codes.weaken
  exact Codes.select (orderWord _) W (Codes.head p) J
    ((Codes.location f).map (Map.resize f _) E f (orderWord _) W (fun _ => widened _ _))

theorem address (f : FastNat S p) (fa : FastNat S a) (fb : FastNat S b) :
    Codes S (fun i => addressCode (p i) (a i) (b i)) := by
  have W := fa.add fb
  have H := fa.tagWidth fb
  unfold addressCode
  apply Codes.weaken
  exact ((Codes.header p).both (Codes.payload f fa fb)).map (Map.joinLines _ W)
    ((orderWord _).join (orderWord _) (.const S 3)) H (orderWord _) H (fun _ => read_join _ _)

theorem covers (f : FastNat S p) (fa : FastNat S a) (ta : Tiny S a)
    (fb : FastNat S b) (tb : Tiny S b) :
    Codes S (fun i => coversCode (p i) (a i) (b i)) := by
  have E := orderWord p
  unfold coversCode
  apply Codes.weaken
  exact (Codes.head p).choose
    (((Codes.degree f).thenDo (Codes.ltConst f (fa.two ta)) E f).meet
      ((Codes.location f).thenDo (Codes.ltConst f (fb.two tb)) E f))
    ((Codes.location f).thenDo (Codes.ltConst f ((fa.add fb).two (ta.add tb))) E f)
end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
