import UnitaryQFT.Printer.WordOps
import UnitaryQFT.BitPlans.Quantify

/-! A bit of a weighted sum refers either to a selected input or to zero. The same address program handles all source positions. -/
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

open BitPlans
variable {I : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Key (I i)]
    {idx : ∀ i, Index (I i)}

theorem Indexing.flags (v : Indexing S idx) :
    Order S (fun i => Code.flags (idx i)) := by
  refine ⟨⟨fun h _ j => v.order.back.on h j.fst⟩,⟨fun h _ j => ?_⟩⟩
  exact (v.order.go.on h j).pair (Fast.trivial _)

theorem Indexing.bits (v : Indexing S idx) (fm : FastNat S m) :
    Order S (fun i => (idx i).bits (m i)) := v.order.arr (orderWord _) fm

theorem Map.selectWeight {x : ∀ i, Pos (A i)} (u : FastNat S m) (t : Fast S x) (n : S → ℕ) :
    Map S (fun i => Code.selectWeight (n i) (m i) (A:=A i) (x i)) := by
  constructor
  intro T r l j hj
  apply Fast.branch (P:=fun i => (m (r i)).testBit (j i).val = true)
    (FastNat.bool ((u.pull l).digit hj.val)).test
  · intro U q h he
    simp only [Code.selectWeight,he,if_true]
    exact (t.pull (l.comp h)).inr _
  · intro U q h he
    simp only [Code.selectWeight,he]
    exact (Fast.constant U false).inl _

namespace Codes
theorem weighted (v : Indexing S idx) (fn : FastNat S n) (fm : FastNat S m) :
    Codes S (fun i => Code.weighted (idx i) (n i) (m i)) := by
  unfold Code.weighted
  apply Codes.same
  apply Codes.sumRead fn v
  intro T r l j hj
  exact Map.selectWeight (fm.pull l) (hj.pair (Fast.trivial T)) _

theorem count (v : Indexing S idx) (fn : FastNat S n) :
    Codes S (fun i => Code.count (idx i) (n i)) := weighted v fn (.const S 1)

theorem few (v : Indexing S idx) (fn : FastNat S n) (fm : FastNat S m)
    (p : ∀ i, (idx i).count < 2 ^ n i) :
    Codes S (fun i => Code.few (idx i) (n i) (m i) (p i)) :=
  ((count v fn).thenDo (leConst fn fm) (orderWord _) fn).plan.mono (by intro i; omega)

theorem toWord (v : Indexing S idx) : Codes S (fun i => Code.toWord (idx i)) := by
  unfold Codes Code.toWord
  apply Plans.fromRead (orderWord _) v.count
  exact ⟨fun h _ j => ((v.order.go.on h j).pair (Fast.trivial _)).inr _⟩

theorem allOff (v : Indexing S idx) : Codes S (fun i => Code.allOff (idx i)) :=
  ((toWord v).thenDo (isZero v.count) (orderWord _) v.count).plan.mono (by intro i; omega)

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {f : ∀ i, I i → A i → Bool} {z : ∀ i j, Code (f i j) (n i)}
    {t : ∀ i, Read (A i) (I i → Bool)} {u : ∀ i, A i → I i → Bool}

theorem vector (v : Indexing S idx) (fn : FastNat S n)
    (q : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, I (r i)}, Fast T j →
      Codes T (fun i => z (r i) (j i))) : Codes S (fun i => Code.vector (idx i) (z i)) :=
  gather v (orderBool S) (.const S 1) fn q

theorem noneSet (v : Indexing S idx) (fn : FastNat S n)
    (q : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, I (r i)}, Fast T j →
      Codes T (fun i => z (r i) (j i))) : Codes S (fun i => Code.noneSet (idx i) (z i)) := by
  unfold Code.noneSet
  apply Codes.weaken
  exact (vector v fn q).thenDo (allOff v) v.flags v.count

theorem every (v : Indexing S idx) (fn : FastNat S n)
    (q : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, I (r i)}, Fast T j →
      Codes T (fun i => z (r i) (j i))) : Codes S (fun i => Code.every (idx i) (z i)) := by
  unfold Code.every
  apply Codes.weaken
  apply Codes.same
  apply noneSet v (fn.add (.const S 20))
  intro T r l j hj
  exact (q l hj).inv

theorem bitAt [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    {f : ∀ i, A i → B i} {x : ∀ i, Read (A i) (B i)} {j : ∀ i, Pos (B i)}
    (v : Map S x) (a : Fast S j) (p : ∀ i, Reads (x i) (f i)) :
    Codes S (fun i => Code.bitAt (p i) (j i)) :=
  Plans.fromRead (orderBool S) (FastNat.const S 1) (Map.const _ (v.app a))

theorem entry {j : ∀ i, I i} (v : Map S t) (a : Fast S j)
    (p : ∀ i, Reads (t i) (u i)) : Codes S (fun i => Code.entry (p i) (j i)) :=
  bitAt v (a.pair (Fast.trivial S)) p

theorem small (v : Indexing S idx) (fn : FastNat S n) (fm : FastNat S m)
    (x : Map S t) (p : ∀ i, Reads (t i) (u i)) (e : ∀ i, (idx i).count < 2 ^ n i) :
    Codes S (fun i => Code.small (idx i) (n i) (m i) (p i) (e i)) := by
  unfold Code.small
  apply Codes.weaken
  exact (few v fn fm e).pre x v.flags v.count p

theorem subset {t' : ∀ i, Read (A i) (I i → Bool)} {u' : ∀ i, A i → I i → Bool}
    (v : Indexing S idx) (x : Map S t) (y : Map S t')
    (p : ∀ i, Reads (t i) (u i)) (p' : ∀ i, Reads (t' i) (u' i)) :
    Codes S (fun i => Code.subset (idx i) (p i) (p' i)) := by
  unfold Code.subset
  apply Codes.weaken
  apply Codes.same
  apply noneSet v (.const S (6+(6+20)+39))
  intro T r l j hj
  exact (entry (x.pull l) hj (fun i => p (r i))).meet
    (entry (y.pull l) hj (fun i => p' (r i))).inv
end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
