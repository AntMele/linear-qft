import UnitaryQFT.Printer.SparseRequests
import UnitaryQFT.Select.Linear

/-! The high bits select a word in the table. The remaining bits specify a single bit of that word. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Wired.Order Compact Select
variable {S T U : Frame} {r : T → S}
  {m n k a b g h d s w q p u v : S → ℕ} {c : Compact.Machine} {j : ∀ i, Fin (m i)}

theorem Map.window (fs : FastNat S s) (w : S → ℕ) (fd : FastNat S d) :
    Map S (fun i => windowWires (s i) (w i) (d i)) := by
  constructor
  intro T r l j hj
  have H := hj.val.add (fd.pull l)
  apply Fast.branch (P:=fun i => (j i).val+d (r i) < s (r i)) (H.lt (fs.pull l))
  · intro U x z h
    simp only [windowWires,h,↓reduceDIte]
    exact ((H.pull z).fin h).inr _
  · intro U x z h
    simp only [windowWires,h,↓reduceDIte]
    exact (Fast.fixed _ false).inl _

theorem Codes.oneDigit (fd : FastNat S d) (td : Tiny S d) (hj : Fast S j) :
    Codes S (fun i => Select.oneDigit (d i) (j i)) := by
  have C := ((((FastNat.const S 7).mul fd).add
    ((FastNat.const S 68100).mul fd.succ)).add (.const S 6)).add (.const S 39)
  unfold Select.oneDigit
  apply Codes.weaken
  apply Codes.same
  apply Codes.inv
  apply Codes.noneSet (Indexing.fin (fd.two td)) C
  intro T r l t ht
  apply Codes.meet
  · apply Codes.pre (Codes.eqConst (fd.pull l) ht.val) _ (orderWord _) (fd.pull l)
    · exact fun _ _ _ => rfl
    · exact ⟨fun z _ x => (((hj.pull (l.comp z)).pair x).inl _).inr _⟩
  · exact Codes.wire (((hj.pull l).pair ht).inr _)

theorem Codes.digits (fm : FastNat S m) (fd : FastNat S d) (td : Tiny S d) :
    Codes S (fun i => digitCode (m i) (d i)) := by
  have C := ((FastNat.const S 700000).mul (fd.two td)).mul fd.succ
  unfold digitCode
  apply Codes.vector (Indexing.fin fm) C
  intro T r l j hj
  exact Codes.oneDigit (fd.pull l) (td.pull l.toOver) hj

theorem Codes.high (fs : FastNat S s) (fm : FastNat S m) (fq : FastNat S q) (tq : Tiny S q)
    (fd : FastNat S d) (td : Tiny S d) :
    Codes S (fun i => highCode (s i) (m i) (q i) (d i)) := by
  have P := fq.two tq
  have D := fd.two td
  unfold Codes highCode Code.read
  apply Plans.fromRead ((Order.words m fq).join (Order.words _ D) (fm.mul fq))
    ((fm.mul fq).add (P.mul D))
  apply Map.elim
  · constructor
    intro T r l j hj
    apply Fast.inr
    apply Fast.inr
    apply Fast.pair hj.fst
    exact Fast.byValue (hj.snd.val.add (fd.pull l))
  · constructor
    intro T r l j hj
    have H := (Map.window (fs.pull l) (fun i => 2^d (r i)) (hj.fst.val.mul (D.pull l))).app hj.snd
    apply Fast.either H
    · intro U x z y v h
      simp only [h,Sum.elim_inl]
      exact v.inl _
    · intro U x z y v h
      simp only [h,Sum.elim_inr]
      exact (v.inl _).inr _

theorem Codes.low (s : S → ℕ) (fm : FastNat S m) (q : S → ℕ) (fd : FastNat S d) :
    Codes S (fun i => lowCode (s i) (m i) (q i) (d i)) := by
  unfold Codes lowCode Code.read
  apply Plans.fromRead (Order.words m fd) (fm.mul fd)
  constructor
  intro T r l j hj
  apply Fast.inr
  apply Fast.inr
  apply Fast.pair hj.fst
  exact Fast.byValue hj.snd.val

theorem HasGraph.shaped (l : HasGraph S c.net.reader) (fm : FastNat S m)
    (fs : FastNat S s) (fd : FastNat S d) (td : Tiny S d)
    (fq : FastNat S q) (tq : Tiny S q) (fv : FastNat S v) (tv : Tiny S v)
    (h : ∀ i, Fits c (m i) (p i) (d i) (q i) (v i)) :
    Codes S (fun i => Select.shaped (s i) (h i)) := by
  have hp : (fun i => q i+d i) = p := funext (fun i => (h i).split)
  subst p
  have P := fq.two tq
  have D := fd.two td
  unfold Select.shaped
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo _ (Codes.digits fm fd td)
    ((Order.words m fd).join (Order.words m D) (fm.mul fd)) ((fm.mul fd).add (fm.mul D))
  apply Codes.both (Codes.low s fm q fd)
  exact (Codes.high fs fm fq tq fd td).thenDo (l.requested (c:=c) fm fq tq D
    fq.succ tq.inc fv tv (fun i => (h i).wide) (fun i => (h i).count))
    ((Order.words m fq).join (Order.words _ D) (fm.mul fq)) ((fm.mul fq).add (P.mul D))

theorem HasGraph.linear (l : HasGraph S c.net.reader) (fs : FastNat S s) (fm : FastNat S m)
    (f : FastNat S p) (t : Tiny S p)
    (h : ∀ i, allowance c*(m i+1)*(p i+2)^5 ≤ 2^p i) :
    Codes S (fun i => Select.linear c (s i) (p i) (m i) (h i)) := by
  have H := f.add (.const S 2)
  have D := (FastNat.const S 2).clog (H.pow 3)
  have Q := f.sub D
  have V := Q.sub ((FastNat.const S 2).clog (H.pow 2))
  exact l.shaped (c:=c) fm fs D ((H.pow 3).bits.clog _) Q (t.le (fun _ => Nat.sub_le ..))
    V (t.le (fun _ => (Nat.sub_le ..).trans (Nat.sub_le ..))) (fun i => fits c (h i))

end UnitaryQFT.Preprocessing.Wired.Printer
