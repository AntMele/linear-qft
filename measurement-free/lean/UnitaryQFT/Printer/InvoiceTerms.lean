import UnitaryQFT.Printer.SendJobs

/-! Sum the charge for each active row and for the occupied slots within that row. -/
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

namespace Codes

theorem skip (fk : FastNat S k) (fw : FastNat S w) (fv : Fast S v) :
    Codes S (fun i => skipCode (k i) (w i) (v i)) := by
  unfold skipCode
  apply Codes.weaken
  apply Codes.same
  exact Codes.select (orderWord _) fw (yes fk fv) (Codes.number _ (.const S 0) fw)
    (Codes.number _ (.const S 1) fw)

theorem rowFee (fk : FastNat S k) (fp : FastNat S p) :
    Codes S (fun i => Routing.rowCode (k i) (p i)) := by
  let W := fp.counter
  let Z := (FastNat.const S 1).add ((FastNat.const S 3).mul (fk.add (.const S 2)))
  have P (j : Fin 3) := skip fk W (Fast.constant S j)
  have L := ((P 0).plus (P 1) W).plus (P 2) W
  have E := Codes.select (orderWord _) W (ticketCubic S k) L (Codes.number _ (.const S 1) W)
  have V := (Codes.number _ (Z.add fp.succ) W).plus E W
  unfold Routing.rowCode
  apply Codes.weaken
  apply Codes.same
  exact Codes.select (orderWord _) W (ticketSelected S k) V (Codes.number _ (.const S 0) W)

theorem surcharge (fm : FastNat S m) (fk : FastNat S k) (fp : FastNat S p) :
    Codes S (fun i => surchargeCode (m i) (k i) (p i)) := by
  let V := Layout.header fk
  let R := Pins.root S (fun i => Routing.Rows (m i) (k i))
  unfold surchargeCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.plus _ (Codes.number _ fp.succ fp.counter) fp.counter
  apply sumRows fm (((FastNat.const S 7).mul V.width).add
    ((FastNat.const S 1000000).mul ((fp.add fk).add (.const S 2)))) fp.counter
  intro T r l j hj
  exact ((R.pull l).idx hj).project (V.order.pull l) (V.width.pull l) (rowFee (fk.pull l) (fp.pull l))

theorem slotPrice (fk : FastNat S k) (fp : FastNat S p) (fb : FastNat S b) :
    Codes S (fun i => priceCode (k i) (p i) (b i)) := by
  let W := fp.counter
  let Z := ((FastNat.const S 96).mul fp).sub fk
  let R := Pins.root S (fun i => Lottery.Choice (p i))
  have L := R.snd.snd.project (orderWord _) fp (liftWidth fp W)
  unfold priceCode
  apply Codes.weaken
  apply Codes.same
  exact Codes.select (orderWord _) W R.fst.flag
    ((Codes.number _ Z.succ W).plus L W) (Codes.number _ fb W)

theorem drawCount (fp : FastNat S p) : Codes S (fun i => drawsCode (p i)) := by
  let R := Pins.root S (fun i => Lottery.Choice (p i))
  unfold drawsCode
  apply Codes.weaken
  apply Codes.same
  exact Codes.select (orderWord _) fp.counter R.fst.flag
    (Codes.number _ (fp.add (.const S 3)) fp.counter) (Codes.number _ (.const S 1) fp.counter)

theorem countSlots {f : ∀ i, Lottery.Choice (p i) → ℕ}
    {z : ∀ i, Code (fun x => (f i x : Word (Routing.width (p i)))) (14000*(p i+2))}
    (fn : FastNat S n) (fp : FastNat S p) (s t : S → ℕ) (u : Codes S z) :
    Codes S (fun i => Routing.occupied (f:=f i) (n i) (s i) (t i) (z i)) := by
  let R := Pins.root S (fun i => Ledger (n i) (p i) (s i) (t i))
  let V := Layout.pick fp
  unfold Routing.occupied
  apply Codes.weaken
  apply sumRows fn ((FastNat.const S 30000).mul (fp.add (.const S 2))) fp.counter
  intro T r l j hj
  let U := R.pull l
  let W := fp.counter.pull l
  apply Codes.weaken
  apply Codes.same
  exact Codes.select (orderWord _) W (U.fst.fst.idx hj).flag
    ((U.snd.idx hj).fst.project (V.order.pull l) (V.width.pull l) (u.pull l))
    (Codes.number _ (.const T 0) W)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
