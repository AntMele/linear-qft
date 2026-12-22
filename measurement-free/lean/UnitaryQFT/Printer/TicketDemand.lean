import UnitaryQFT.Printer.TicketTests
import UnitaryQFT.Printer.SampleSum

/-! Sum the three requested degrees in each row before testing the total demand. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ}
open BitPlans Replicate
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {p w J L : S → ℕ} {l : ∀ i, Codec (A i) (a i)} {x : ∀ i, Codec (B i) (b i)}
    {c : Compact.Machine}

open Drawing
variable {s t j w₁ : S → ℕ}
open Strips
variable {D₀ : ℕ} {u : ∀ i, Strips.Ready (p i) (s i+t i) (h i) (b i) D₀}
open Routing Events
variable {E : ∀ i, Pos (A i) ≃ Fin (a i)} {F : ∀ i, Pos (B i) ≃ Fin (b i)}
variable {v : S → Fin 3}

theorem FastNat.counter (fp : FastNat S p) : FastNat S (fun i => Routing.width (p i)) :=
  ((FastNat.const S 3).mul fp).add (.const S 8)

theorem Layout.counters (fp : FastNat S p) (tp : Tiny S p) :
    Layout S (fun i => counterPins (p i)) :=
  (Layout.word fp.counter).pair ((Layout.word fp.counter).pair (Layout.pad fp tp))

namespace Codes

theorem sumRows {f : ∀ i, Fin (m i) → A i → ℕ}
    {z : ∀ i j, Code (fun x => (f i j x : Word (w i))) (g i)}
    (fm : FastNat S m) (fg : FastNat S g) (fw : FastNat S w)
    (b : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, Fin (m (r i))}, Fast T j →
      Codes T (fun i => z (r i) (j i))) :
    Codes S (fun i => Routing.sumCode (f:=f i) (z i)) := by
  unfold Routing.sumCode
  apply Codes.same
  exact tally fm fg fw b

theorem rowSum (fk : FastNat S k) (fw : FastNat S w) :
    Codes S (fun i => degreeSum (k i) (w i)) := by
  unfold degreeSum
  apply sumRows (.const S 3) ((FastNat.const S 41000).mul ((fw.add fk).add (.const S 2))) fw
  intro T r l j hj
  exact ticketDegree (fk.pull l) (fw.pull l) hj

theorem demand (fm : FastNat S m) (fk : FastNat S k) (fp : FastNat S p) :
    Codes S (fun i => Routing.demand (m i) (k i) (p i)) := by
  let R := Pins.root S (fun i => Routing.Rows (m i) (k i))
  let V := Layout.header fk
  let W := fp.counter
  let L := (FastNat.const S 3).tally
    ((FastNat.const S 41000).mul ((W.add fk).add (.const S 2))) W
  unfold Routing.demand
  apply Codes.weaken
  apply sumRows fm (((FastNat.const S 7).mul V.width).add L) W
  intro T r l j hj
  exact ((R.pull l).idx hj).project (V.order.pull l) (V.width.pull l) (rowSum (fk.pull l) (W.pull l))

theorem nonemptyRows (fm : FastNat S m) (fk : FastNat S k) :
    Codes S (fun i => nonemptyCode (m i) (k i)) := by
  let V := Layout.header fk
  let R := Pins.root S (fun i => Routing.Rows (m i) (k i))
  unfold nonemptyCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.inv
  apply Codes.noneSet (Indexing.fin fm) (((FastNat.const S 7).mul V.width).add (.const S 6))
  intro T r l j hj
  exact ((R.pull l).idx hj).project (V.order.pull l) (V.width.pull l) (ticketSelected T _)

theorem eligible (fm : FastNat S m) (fk : FastNat S k) (fp : FastNat S p) (tp : Tiny S p)
    (fd : FastNat S d) (hk : ∀ i, k i < p i) (hm : ∀ i, m i ≤ 2^p i) :
    Codes S (fun i => eligibleCode (d i) (hk i) (hm i)) := by
  unfold eligibleCode
  apply Codes.weaken
  apply Codes.same
  exact (nonemptyRows fm fk).meet ((demand fm fk fp).thenDo
    (leConst fp.counter (fd.mul (fp.capacitySlots tp))) (orderWord _) fp.counter)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
