import UnitaryQFT.Printer.ShortWord
import UnitaryQFT.Select.Parameters

/-! Preparing the long table, shortening the list of requests and restoring the selected bits to their original positions. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Wired.Order Compact Select
variable {S T U : Frame} {r : T → S}
  {m n k a b g h d s w q p u v : S → ℕ} {c : Compact.Machine} {j : ∀ i, Fin (m i)}

theorem Order.long (fm : FastNat S m) (fp : FastNat S p) (tp : Tiny S p) :
    Order S (fun i => longOrder (m i) (p i)) :=
  (orderWord _).join (orderRecords fm fp) (fp.two tp)

theorem Order.inputOrder (fs : FastNat S s) (m : S → ℕ) (fp : FastNat S p) :
    Order S (fun i => Select.inputOrder (s i) (m i) (p i)) :=
  (orderWord s).join (Order.words m fp) fs

theorem HasGraph.reduce (l : HasGraph S c.net.reader) (fm : FastNat S m)
    (fp : FastNat S p) (tp : Tiny S p) (fk : FastNat S k) :
    Codes S (fun i => Select.reduce c (m i) (p i) (k i)) := by
  have P := fp.two tp
  have H := fk.size c
  unfold Select.reduce
  apply Codes.weaken
  apply Codes.both
  · unfold Codes Code.read
    exact Plans.fromRead (orderWord _) P ⟨fun _ _ x => (x.inl _).inr _⟩
  · apply Codes.map _ _ (orderRecords H fp) (H.add (H.mul fp)) (Order.words _ fp) (H.mul fp)
    · exact fun _ _ _ => rfl
    · apply Codes.pre (l.forward (c:=c) fm fk fp) _ (orderRecords fm fp) (fm.add (fm.mul fp))
      · exact fun _ _ _ => rfl
      · exact ⟨fun _ _ x => (x.inr _).inr _⟩
    · exact ⟨fun _ _ x => (x.inr _).inr _⟩

theorem Codes.toSingles (fn : FastNat S n) : Codes S (fun i => Select.toSingles (n i)) := by
  unfold Codes Select.toSingles Code.read
  exact Plans.fromRead (Order.words n (.const S 1)) (fn.mul (.const S 1))
    ⟨fun _ _ x => (x.fst.pair (Fast.trivial _)).inr _⟩

theorem HasGraph.longRead (l : HasGraph S c.net.reader) (fm : FastNat S m)
    (fp : FastNat S p) (tp : Tiny S p) (fk : FastNat S k)
    (h : ∀ i, allowance c*(c.size (k i)+1)*(p i+2)^5 ≤ 2^p i) :
    Codes S (fun i => Select.longRead c (m i) (p i) (k i) (h i)) := by
  have P := fp.two tp
  have H := fk.size c
  have J := FastNat.const S 1
  unfold Select.longRead
  apply Codes.weaken
  apply Codes.map _ _ (Order.words m J) (fm.mul J) (Order.flags fm) fm
  · exact fun _ _ _ => rfl
  · apply Codes.thenDo _ (l.reverse (c:=c) fm fk J)
      ((Order.flags fm).join (Order.words _ J) fm) (fm.add (H.mul J))
    apply Codes.both
    · unfold Codes Code.read
      exact Plans.fromRead (Order.flags fm) fm ⟨fun _ _ x => ((x.inl _).inr _).inr _⟩
    · exact ((l.reduce (c:=c) fm fp tp fk).thenDo (l.linear (c:=c) P H fp tp h)
        (Order.inputOrder P _ fp) (P.add (H.mul fp))).thenDo (Codes.toSingles H) (Order.flags H) H
  · exact ⟨fun _ _ x => (x.fst.pair (Fast.constant _ (0 : Fin 1))).inr _⟩

theorem Codes.mergeFlags (fm : FastNat S m) :
    Codes S (fun i => mergeCode (m i)) := by
  unfold mergeCode
  apply Codes.vector (Indexing.fin fm) (.const S 221)
  intro T r l j hj
  apply Codes.choose
  · exact Codes.wire ((hj.pair (Fast.trivial T)).inl _)
  · exact Codes.wire (((hj.pair (Fast.trivial T)).inl _).inr _)
  · exact Codes.wire (((hj.pair (Fast.trivial T)).inr _).inr _)

theorem HasGraph.hybrid (l : HasGraph S c.net.reader) (fm : FastNat S m)
    (fp : FastNat S p) (tp : Tiny S p) (fd : FastNat S d) (td : Tiny S d) (fk : FastNat S k)
    (h : ∀ i, allowance c*(c.size (k i)+1)*(p i+2)^5 ≤ 2^p i) :
    Codes S (fun i => hybridCode c (m i) (p i) (d i) (k i) (h i)) := by
  have E := Order.flags fm
  have P := fp.two tp
  have D := fd.two td
  unfold hybridCode
  apply Codes.weaken
  apply Codes.thenDo _ (Codes.mergeFlags fm) (E.join (E.join E fm) fm) (fm.add (fm.add fm))
  apply Codes.both
  · unfold Codes Code.read
    exact Plans.fromRead E fm ⟨fun _ _ x => (((x.inl _).inr _).inl _).inr _⟩
  · apply Codes.both
    · apply Codes.pre (l.longRead (c:=c) fm fp tp fk h) _ (Order.long fm fp tp)
        (P.add (fm.add (fm.mul fp)))
      · exact fun _ _ _ => rfl
      · exact ⟨fun _ _ x => (x.inl _).inr _⟩
    · apply Codes.pre (Codes.denseMany fm fd td) _ (Order.inputOrder D m fd)
        (D.add (fm.mul fd))
      · exact fun _ _ _ => rfl
      · exact ⟨fun _ _ x => (x.inr _).inr _⟩

theorem HasGraph.sampler (l : HasGraph S c.net.reader) (fm : FastNat S m)
    (fp : FastNat S p) (tp : Tiny S p) (fd : FastNat S d) (td : Tiny S d) (fk : FastNat S k)
    (h : ∀ i, Select.Ready c (m i) (p i) (d i) (k i)) :
    Codes S (fun i => Select.sampler c (m i) (p i) (d i) (k i) (h i)) :=
  (l.hybrid (c:=c) fm fp tp fd td fk (fun i => (h i).limit)).weaken (fun i => (h i).charge)

end UnitaryQFT.Preprocessing.Wired.Printer
