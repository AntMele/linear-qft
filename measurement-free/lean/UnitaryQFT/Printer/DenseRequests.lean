import UnitaryQFT.Printer.Lookups
import UnitaryQFT.Printer.Compaction
import UnitaryQFT.Select.Groups

/-! Addresses in a dense table are the row numbers. Splitting a long request list into groups uses division and remainder. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Wired.Order Compact Select
variable {S T U : Frame} {r : T → S}
  {m n k a b g h d s w q p u v : S → ℕ} {c : Compact.Machine} {j : ∀ i, Fin (m i)}

theorem FastNat.two (f : FastNat S p) (t : Tiny S p) :
    FastNat S (fun i => 2^p i) := (FastNat.const S 2).power f t

theorem Order.words (m : S → ℕ) (f : FastNat S p) :
    Order S (fun i => Wired.Order.arr (wordOrder (p i)) (m i)) :=
  (orderWord p).array (A:=fun i => Word (p i)) f m

theorem Order.flags (f : FastNat S m) :
    Order S (fun i => Code.lineOrder (m i)) := (Indexing.fin f).flags

theorem Order.boolRows (m : S → ℕ) (f : FastNat S p) :
    Order S (fun i => Wired.Order.arr (rowOrder boolOrder (p i)) (m i)) :=
  ((orderBool S).row (A:=fun _ => Bool) f).array (A:=fun i => Row (p i) Bool)
    ((FastNat.const S 1).row f) m

theorem Codes.denseInput (f : FastNat S p) (t : Tiny S p) :
    Codes S (fun i => denseInputCode (p i)) := by
  have P := f.two t
  have W := P.mul (f.add (.const S (1+1)))
  unfold Codes denseInputCode Code.read
  apply Plans.fromRead ((Order.boolRows _ f).join (Order.words _ f) W) (W.add (P.mul f))
  apply Map.elim
  · constructor
    intro T r l j hj
    apply Fast.either hj.snd
    · intro U x s y v he
      simp only [he,Sum.elim_inl]
      exact ((hj.fst.val.pull s).digit v.val).bool.inl _
    · intro U x s y v he
      simp only [he,Sum.elim_inr]
      apply Fast.either v
      · intro V q z k hk h
        simp only [h,Sum.elim_inl]
        exact (Fast.fixed _ false).inl _
      · intro V q z k hk h
        simp only [h,Sum.elim_inr]
        exact ((hj.fst.pull (s.comp z)).inl _).inr _
  · exact ⟨fun _ _ x => (x.inr _).inr _⟩

theorem Codes.dense (f : FastNat S p) (t : Tiny S p) :
    Codes S (fun i => Select.dense (p i)) := by
  have P := f.two t
  have W := P.mul (f.add (.const S (1+1)))
  unfold Select.dense
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo (Codes.denseInput f t) _ ((Order.boolRows _ f).join (Order.words _ f) W)
    (W.add (P.mul f))
  apply Codes.query (A:=fun _ => Bool) (orderBool S) (.const S 1) P P f f.succ t.inc

theorem Map.splitRead {z : ∀ i, Fin (groups (m i) (p i))}
    (fm : FastNat S m) (f : FastNat S p) (t : Tiny S p) (hz : Fast S z) :
    Map S (fun i => Select.splitRead (p i) (z i)) := by
  unfold Select.splitRead
  apply Map.elim
  · exact ⟨fun _ _ x => (x.inl _).inr _⟩
  · constructor
    intro T r l j hj
    have H := (orderFinProd (fun i => groups (m i) (p i)) (f.two t)).go.on l
      ((hz.pull l).pair hj.fst)
    apply Fast.branch (P:=fun i => (finProdFinEquiv (z (r i),(j i).1)).val < m (r i))
      (H.val.lt (fm.pull l))
    · intro U x s h
      simp only [h,↓reduceDIte]
      exact ((((H.val.pull s).fin h).pair (hj.snd.pull s)).inr _).inr _
    · intro U x s h
      simp only [h,↓reduceDIte]
      exact (Fast.fixed _ false).inl _

theorem Codes.denseMany (fm : FastNat S m) (f : FastNat S p) (t : Tiny S p) :
    Codes S (fun i => Select.denseMany (m i) (p i)) := by
  have P := f.two t
  have G : FastNat S (fun i => groups (m i) (p i)) := (fm.div P).succ
  have E := (orderWord _).join (Order.words (fun i => 2^p i) f) P
  have W := P.add (P.mul f)
  have C := ((FastNat.const S 7).mul W).add (((FastNat.const S 9000000).mul P).mul
    ((f.add (.const S 2)).pow 3))
  unfold Select.denseMany
  apply Codes.weaken
  apply Codes.same
  apply Codes.map _ _ ((Order.flags P).array (A:=fun i => Marks (2^p i)) P _)
    (G.mul P) (Order.flags fm) fm
  · exact fun _ _ _ => rfl
  · apply Codes.gather (Indexing.fin G) (Order.flags P) P C
    intro T r l j hj
    apply Codes.pre ((Codes.dense f t).pull l)
      (Map.splitRead (fm.pull l) (f.pull l) (t.pull l.toOver) hj) (E.pull l) (W.pull l)
  · constructor
    intro T r l j hj
    have H : Fast T (fun i => offset (j i).1 (p (r i))) := by
      apply (orderFinProd (fun i => groups (m i) (p i)) P).back.on l
      exact Fast.byValue hj.fst.val
    exact (H.fst.pair (H.snd.pair hj.snd)).inr _

end UnitaryQFT.Preprocessing.Wired.Printer
