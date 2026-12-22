import HexagonV2.Routed.Contract

/-!
# A common routed address array

The degree bound guarantees enough output slots. For every accepted
choice, reading headers and then a payload uses the same rank and
group labels.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open HexagonV2.Transport HexagonV2.Marks

variable {p q t g m D h u v w n H k a b c s r e B : ℕ}
  {A : Type} [Reg A] [Fintype A] [DecidableEq A]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

variable (R : Replicator m n p k c) (h : ℕ)

theorem heads_valid (x J : Counts m p) (z : R.Coins)
    (hx : total (need h (x,J)) ≤ 2^k) :
    (heads R h ((x,J),z)).2.1 = true ↔
      Fits (R.mask (need h (x,J))) (R.expected (need h (x,J))) z :=
  R.valid _ _ _ _ hx

theorem heads_correct (x J : Counts m p) (z : R.Coins)
    (hx : total (need h (x,J)) ≤ 2^k)
    (hz : Fits (R.mask (need h (x,J))) (R.expected (need h (x,J))) z) :
    heads R h ((x,J),z) =
      (describe x J (R.labels (need h (x,J))),true,R.mask (need h (x,J))) := by
  simp only [heads,Replicator.batch,R.correct _ _ _ _ hx hz]
  refine Prod.ext (funext fun i => ?_) rfl
  cases e : R.labels (need h (x,J)) i <;>
    simp [metadata,asMeta,ranked,rows,describe,Transport.bundle,e,Bucket]

theorem payload_correct (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    (x J : Counts m p) (y : Fin m → A) (z : R.Coins)
    (hx : total (need h (x,J)) ≤ 2^k)
    (hz : Fits (R.mask (need h (x,J))) (R.expected (need h (x,J))) z) :
    payload R h A (((x,J),y),z) = routed (R.labels (need h (x,J))) y := by
  funext i
  simp only [payload,Replicator.batch,R.correct _ _ _ _ hx hz]
  cases e : R.labels (need h (x,J)) i <;>
    simp [routed,ranked,rows,Transport.bundle,e,Bucket]

namespace Setup

variable (Z : Setup p q t g s c r e B) {x J : Counts (2^Z.w) p}

theorem need_bound (ha : active x J) : total (need Z.h (x,J)) ≤ 2^Z.k := by
  have hh : total x + total J ≤ Select.slots p + extra p :=
    Nat.add_le_add ha.2.1 ha.2.2.1.le
  exact (need_blocks _ _).trans ((Nat.add_le_add_left (Nat.div_le_div_right hh) _).trans Z.room)

theorem sized (x J : Counts (2^Z.w) p) : Sized (2^Z.h) x J (need Z.h (x,J)) := by
  intro i
  rw [need_val,Nat.ceilDiv_eq_add_pred_div]

theorem requested (R : Replicator (2^Z.w) n p Z.k c) (ha : active x J) :
    Requested (need Z.h (x,J)) (R.labels (need Z.h (x,J))) := by
  intro T _
  exact R.requested _ (Z.need_bound ha)

end Setup

end HexagonV2.Ports
