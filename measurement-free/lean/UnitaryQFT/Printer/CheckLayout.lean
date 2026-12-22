import UnitaryQFT.Printer.Acceptance

/-! Packing cells uses the inverse of the cell order, followed by division with remainder. Positions past the last cell are checked for zero. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {I J K : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (K i)]
    {u : ∀ i, Index (I i)} {v : ∀ i, Index (J i)} {z : ∀ i, Index (K i)}
    {c : ∀ i, Net (I i) (J i)} {t : ∀ i, Net (J i) (K i)}
    {x : ∀ i, Net (I i) (K i)} {dir : Option Bool}

open Encoding.Sparse

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem Indexing.layout {hn : ∀ i, (u i).count ≤ n i*k i} (e : Indexing S u) (fk : FastNat S k) :
    Map S (fun i => (Code.layoutOf (u i) (hn i)).toFun) := by
  constructor
  intro T r l j hj
  apply (orderFinProd n fk).back.on l
  exact Fast.byValue (e.order.back.on l hj).val

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem Codes.paddingBit (e : Indexing S u) (fk : FastNat S k)
    {j : ∀ i, Fin (n i) × Fin (k i)} (h : Fast S j) :
    Codes S (fun i => Code.paddingBit (u i) (j i)) := by
  have E := (orderFinProd n fk).go.app h
  apply Codes.branch (P:=fun i => (finProdFinEquiv (j i)).val < (u i).count) (E.val.lt e.count)
  · intro T r l hj
    simp only [Code.paddingBit,dif_pos (hj _)]
    apply Codes.same
    exact Codes.fixed (Fast.fixed _ false) _
  · intro T r l hj
    simp only [Code.paddingBit,dif_neg (hj _)]
    apply Codes.same
    apply Codes.wire
    exact (h.fst.pull l).pair ((h.snd.pull l).pair (Fast.trivial _))

omit [∀ i, DecidableEq (I i)] in
theorem Codes.padding (e : Indexing S u) (fn : FastNat S n) (fk : FastNat S k)
    (hn : ∀ i, (u i).count ≤ n i*k i) :
    Codes S (fun i => Code.padding (u i) (hn i)) := by
  unfold Code.padding
  apply Codes.weaken
  apply Codes.same
  apply Codes.noneSet ((Indexing.fin fn).prod (Indexing.fin fk)) (.const S 6)
  exact fun l _ hj => Codes.paddingBit (e.pull l) (fk.pull l) hj

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] in
theorem Indexing.cellIndex (e : Indexing S u) (f : Indexing S v) (q : Indexing S z) :
    Indexing S (fun i => Code.cellIndex (u i) (v i) (z i)) :=
  e.sum (f.sum (q.sum q))

theorem Indexing.checkOrder (f : Indexing S v)
    (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k) :
    Order S (fun i => Code.checkOrder (a i) (n i) (k i) (v i)) :=
  (orderWord _).join ((orderPanel fn fk).join f.flags (fn.mul fk)) fa

end UnitaryQFT.Preprocessing.Wired.Printer
