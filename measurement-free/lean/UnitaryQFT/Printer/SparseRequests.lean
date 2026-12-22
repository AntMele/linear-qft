import UnitaryQFT.Printer.DenseRequests
import UnitaryQFT.Select.Sparse

/-! Printing the address and payload of a record and using the selected rows for a second table query. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Wired.Order Compact Select
variable {S T U : Frame} {r : T → S}
  {m n k a b g h d s w q p u v : S → ℕ} {c : Compact.Machine} {j : ∀ i, Fin (m i)}

theorem Codes.indexPayload (m : S → ℕ) (fq : FastNat S q) (sq : Tiny S q)
    (fw : FastNat S w) :
    Codes S (fun i => Select.indexPayload (m i) (q i) (w i)) := by
  have P := fq.two sq
  unfold Codes Select.indexPayload Code.read
  apply Plans.fromRead ((Indexing.fin P).bits (fq.add fw)) (P.mul (fq.add fw))
  constructor
  intro T r l j hj
  apply Fast.either ((Map.joinLines q fw).on l hj.snd)
  · intro U x s y v he
    simp only [he,Sum.elim_inl]
    exact v.inl _
  · intro U x s y v he
    simp only [he,Sum.elim_inr]
    apply Fast.either v
    · intro V q z k hk h
      simp only [h,Sum.elim_inl]
      exact ((hj.fst.val.pull (s.comp z)).digit hk.val).bool.inl _
    · intro V q z k hk h
      simp only [h,Sum.elim_inr]
      exact (((hj.fst.pull (s.comp z)).pair hk).inr _).inr _

theorem Codes.name (fm : FastNat S m) (fq : FastNat S q) (sq : Tiny S q)
    (fw : FastNat S w) (fu : FastNat S u) (su : Tiny S u) (h : ∀ i, m i+2^q i ≤ 2^u i) :
    Codes S (fun i => nameCode (q i) (w i) (h i)) := by
  unfold nameCode
  apply Codes.both _ (Codes.indexPayload m fq sq fw)
  apply Codes.pre (Codes.markAll fm fq sq fu su h) _ ((Indexing.fin fm).bits fq) (fm.mul fq)
  · exact fun _ _ _ => rfl
  · exact ⟨fun _ _ x => (x.inl _).inr _⟩

theorem Order.wordRows (n : S → ℕ) (fq : FastNat S q) (fw : FastNat S w) :
    Order S (fun i => Wired.Order.arr (rowOrder (wordOrder (w i)) (q i)) (n i)) :=
  ((orderWord w).row (A:=fun i => Word (w i)) fq).array
    (A:=fun i => Row (q i) (Word (w i))) (fw.row fq) n

theorem Codes.rows (fn : FastNat S n) (fq : FastNat S q) (fw : FastNat S w) :
    Codes S (fun i => prepareRows (n i) (q i) (w i)) := by
  have W := fq.add fw
  unfold prepareRows
  apply Codes.weaken
  apply Codes.map _ _ (orderRecords fn W) (fn.add (fn.mul W)) (Order.wordRows n fq fw)
    (fn.mul (fw.row fq))
  · apply Codes.both
    · apply Codes.vector (Indexing.fin fn) (.const S (6+20))
      intro T r l j hj
      apply Codes.inv
      exact Codes.wire ((hj.pair (Fast.trivial T)).inl _)
    · unfold Codes Code.read
      exact Plans.fromRead ((Indexing.fin fn).bits W) (fn.mul W) ⟨fun _ _ x => (x.inr _).inr _⟩
  · constructor
    intro T r l j hj
    apply Fast.either hj.snd
    · intro U x s y v he
      simp only [he,Sum.elim_inl]
      apply Fast.inr
      apply Fast.inr
      apply Fast.pair (hj.fst.pull s)
      exact Fast.byValue (v.val.add (fw.pull (l.comp s)))
    · intro U x s y v he
      simp only [he,Sum.elim_inr]
      apply Fast.either v
      · intro V g z k hk h
        simp only [h,Sum.elim_inl]
        exact (((hj.fst.pull (s.comp z)).pair (Fast.trivial V)).inl _).inr _
      · intro V g z k hk h
        simp only [h,Sum.elim_inr]
        apply Fast.inr
        apply Fast.inr
        apply Fast.pair (hj.fst.pull (s.comp z))
        exact Fast.byValue hk.val

theorem HasGraph.collapse (v : HasGraph S c.net.reader) (fm : FastNat S m)
    (fq : FastNat S q) (sq : Tiny S q) (fw : FastNat S w) (fu : FastNat S u)
    (su : Tiny S u) (h : ∀ i, m i+2^q i ≤ 2^u i) :
    Codes S (fun i => collapseCode c (q i) (w i) (h i)) := by
  have P := fq.two sq
  have H := fm.size c
  have W := fq.add fw
  unfold collapseCode
  apply Codes.weaken
  apply Codes.both
  · exact ((Codes.name fm fq sq fw fu su h).thenDo (v.forward (c:=c) P fm W)
      (orderRecords P W) (P.add (P.mul W))).thenDo (Codes.rows H fq fw)
      (orderRecords H W) (H.add (H.mul W))
  · unfold Codes Code.read
    exact Plans.fromRead ((Indexing.fin fm).bits fq) (fm.mul fq)
      ⟨fun _ _ x => (x.inl _).inr _⟩

theorem HasGraph.requested (l : HasGraph S c.net.reader) (fm : FastNat S m)
    (fq : FastNat S q) (sq : Tiny S q) (fw : FastNat S w) (fu : FastNat S u)
    (su : Tiny S u) (fv : FastNat S v) (sv : Tiny S v)
    (h : ∀ i, m i+2^q i ≤ 2^u i) (hv : ∀ i, c.size (m i)+m i ≤ 2^v i) :
    Codes S (fun i => Select.requested c (q i) (w i) (h i) (hv i)) := by
  have H := fm.size c
  have W := H.mul (fw.row fq)
  unfold Select.requested
  apply Codes.same
  exact (l.collapse (c:=c) fm fq sq fw fu su h).thenDo
    (Codes.query (A:=fun i => Word (w i)) (orderWord w) fw fm H fq fv sv hv)
    ((Order.wordRows _ fq fw).join (Order.words m fq) W) (W.add (fm.mul fq))

end UnitaryQFT.Preprocessing.Wired.Printer
