import UnitaryQFT.Printer.EnableRows

/-! To locate an active row we inspect a bounded list of possible preimages. -/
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
open Pivots Encoding.Sparse
variable {M : ∀ i, Matrix (J i) (I i) ℤ} {j₀ : S → Fin 3}
variable {π : ∀ i, Pivots.Route (I i) (J i) (d i)}
    {o : ∀ i, I i} {j' : ∀ i, J i} {k' : ∀ i, Fin (d i)}
    {φ : ∀ i, (J i → Bool) → I i → Bool} {z₀ : ∀ i, Code (φ i) (b i)}


structure Slots (S : Frame) {I J : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] {d : S → ℕ}
    (π : ∀ i, Pivots.Route (I i) (J i) (d i)) : Prop where
  width : FastNat S d
  send : Map S (fun i => (π i).send)
  rank : Map S (fun i => (π i).rank)
  probe : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, J (r i)}
    {k : ∀ i, Fin (d (r i))}, Fast T j → Fast T k →
    Codes T (fun i => (π (r i)).probeCode (j i) (k i))

namespace Slots

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
theorem pull (y : Slots S π) (l : Along T S r) :
    Slots T (fun i => π (r i)) :=
  ⟨y.width.pull l,y.send.pull l,y.rank.pull l,fun v _ _ a b => y.probe (l.comp v) a b⟩

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
theorem firstCode (y : Slots S π) (ho : Fast S o) :
    Codes S (fun i => (π i).firstCode (o i)) := by
  unfold Pivots.Route.firstCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.meet
  · apply Codes.wire; exact ho.pair (.trivial _)
  apply Codes.noneSet (Indexing.fin y.width) (.const S 51)
  intro T r l k hk
  unfold Pivots.Route.before
  apply Codes.meet
  · apply Codes.fixed
    apply FastNat.bool
    exact hk.val.lt (y.rank.on l (ho.pull l)).val
  exact y.probe l (y.send.on l (ho.pull l)) hk

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
theorem chosen (y : Slots S π) (e : Indexing S u) :
    Codes S (fun i => (π i).chosen (u i)) := by
  unfold Pivots.Route.chosen
  apply Codes.weaken
  apply Codes.vector e ((FastNat.const S 35000).mul y.width.succ)
  intro T r l o ho
  exact (y.pull l).firstCode ho

theorem active (y : Slots S π) (f : Indexing S v) :
    Codes S (fun i => (π i).activeCodeAll (v i)) := by
  unfold Pivots.Route.activeCodeAll
  apply Codes.weaken
  apply Codes.vector f ((FastNat.const S 35000).mul y.width.succ)
  intro T r l j hj
  unfold Pivots.Route.activeCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.inv
  apply Codes.noneSet (Indexing.fin (y.width.pull l)) (.const T 6)
  intro U r' l' k hk
  exact y.probe (l.comp l') (hj.pull l') hk

theorem rows (y : Slots S π) (e : Indexing S u) (f : Indexing S v) (q : Codes S z₀) :
    Codes S (fun i => (π i).computeRows (v i) (u i) (z₀ i)) := by
  unfold Pivots.Route.computeRows
  apply Codes.same
  exact q.thenDo (y.active f) e.flags e.count

end Slots

end UnitaryQFT.Preprocessing.Wired.Printer
