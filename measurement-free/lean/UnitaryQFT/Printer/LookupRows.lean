import UnitaryQFT.Printer.LookupFields

/-! The printer visits each request once to emit its address and its two validity tests. -/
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

theorem Map.cell (p : S → ℕ) (hj : Fast S j) :
    Map S (fun i => cellRead (m i) (p i) (j i)) :=
  ⟨fun l _ x => ((hj.pull l).pair x).inr _⟩

namespace Codes

theorem addresses (fm : FastNat S m) (fp : FastNat S p)
    (fa : FastNat S a) (fb : FastNat S b) :
    Codes S (fun i => addressList (m i) (p i) (a i) (b i)) := by
  have C := ((FastNat.const S 7).mul fp.digitWidth).add
    ((FastNat.const S 2300).mul ((fp.add fa).add fb).succ)
  unfold addressList
  apply Codes.weaken
  apply Codes.gather (Indexing.fin fm) (orderWord _) (fa.tagWidth fb) C
  intro T r l j hj
  exact ((address fp fa fb).pull l).pre (Map.cell _ hj) (.digit (fp.pull l))
    (fp.digitWidth.pull l) (fun i => atCell _ _ (j i))

theorem valid (fm : FastNat S m) (fp : FastNat S p)
    (fa : FastNat S a) (ta : Tiny S a) (fb : FastNat S b) (tb : Tiny S b) :
    Codes S (fun i => validList (m i) (p i) (a i) (b i)) := by
  have C := ((FastNat.const S 7).mul fp.digitWidth).add
    ((FastNat.const S 103000).mul fp.succ)
  unfold validList
  apply Codes.weaken
  apply Codes.vector (Indexing.fin fm) C
  intro T r l j hj
  exact ((covers fp fa ta fb tb).pull l).pre (Map.cell _ hj) (.digit (fp.pull l))
    (fp.digitWidth.pull l) (fun i => atCell _ _ (j i))

theorem marked (fm : FastNat S m) (fp : FastNat S p) (fa : FastNat S a) (ta : Tiny S a) :
    Codes S (fun i => markList (m i) (p i) (a i)) := by
  have C := ((FastNat.const S 7).mul fp.digitWidth).add
    (((FastNat.const S 103000).mul fp.succ).add (.const S 20))
  unfold markList
  apply Codes.weaken
  apply Codes.vector (Indexing.fin fm) C
  intro T r l j hj
  exact ((covers fp fa ta fa ta).inv.pull l).pre (Map.cell _ hj) (.digit (fp.pull l))
    (fp.digitWidth.pull l) (fun i => atCell _ _ (j i))

theorem keep (fm : FastNat S m) :
    Codes S (fun i => Digits.keep (m i)) := by
  unfold Digits.keep
  apply Codes.vector (Indexing.fin fm) (.const S 51)
  intro T r l j hj
  exact (Codes.wire ((hj.pair (Fast.trivial T)).inl _)).meet
    (Codes.wire ((hj.pair (Fast.trivial T)).inr _))

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
