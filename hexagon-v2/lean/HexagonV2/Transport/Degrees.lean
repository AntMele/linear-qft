import HexagonV2.Transport.Contract

/-!
# Sharing records between two degree lists

One copy supplies a block of at most 2^h slots to both lists. A group
therefore requests the ceiling of the larger degree divided by 2^h.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

abbrev Degrees (m p : ℕ) := Counts m p × Counts m p
abbrev Bucket (p : ℕ) (A : Type) := (Word p × Word p) × Word p × A

def need (h : ℕ) (x : Degrees m p) : Counts m p := fun i =>
  ↑(max (x.1 i).val (x.2 i).val ⌈/⌉ (2^h : ℕ))

def bundle (x : Degrees m p) (y : Fin m → A) : Fin m → Bucket p A :=
  fun i => ((x.1 i,x.2 i),↑i.val,y i)

def Replicator.batch (R : Replicator m n p k c) (h : ℕ)
    (z : (Degrees m p × (Fin m → A)) × R.Coins) : Replicate.Data n p (Bucket p A) × Bool × R.Coins :=
  R.run (Bucket p A) ((need h z.1.1,bundle z.1.1 z.1.2),z.2)

variable {h : ℕ}

theorem ceiling_le (n h : ℕ) : n ⌈/⌉ (2^h : ℕ) ≤ n := by
  have hp : 0 < (2:ℕ)^h := by positivity
  rw [Nat.ceilDiv_eq_add_pred_div,Nat.div_le_iff_le_mul hp]
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp) _) _

theorem need_val (h : ℕ) (x : Degrees m p) (i : Fin m) :
    (need h x i).val = max (x.1 i).val (x.2 i).val ⌈/⌉ (2^h : ℕ) := by
  rw [need,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (ceiling_le ..).trans_lt (max_lt (ZMod.val_lt _) (ZMod.val_lt _))

theorem need_le (h : ℕ) (x : Degrees m p) :
    total (need h x) ≤ total x.1 + total x.2 := by
  rw [total,total,total,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [need_val]
  exact (ceiling_le ..).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem need_blocks (h : ℕ) (x : Degrees m p) :
    total (need h x) ≤ m + (total x.1 + total x.2) / 2^h := by
  have hp : 0 < (2:ℕ)^h := by positivity
  let v (i : Fin m) := (x.1 i).val + (x.2 i).val
  calc
    _ ≤ ∑ i, (1 + v i / 2^h) := by
      refine sum_le_sum fun i _ => ?_
      rw [need_val,Nat.ceilDiv_eq_add_pred_div,add_comm 1,←Nat.add_div_right _ hp]
      apply Nat.div_le_div_right
      unfold v
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      apply Nat.add_le_add_left
      rw [Nat.le_div_iff_mul_le hp,sum_mul,total,total,←sum_add_distrib]
      exact sum_le_sum fun i _ => by rw [mul_comm]; exact Nat.mul_div_le (v i) _

theorem Replicator.batch_price (R : Replicator m n p k c) (x : Degrees m p)
    (hx : total (need h x) ≤ 2^k) :
    price (R.mask (need h x)) ≤ c * (total x.1 + total x.2) :=
  (R.price_le _ hx).trans (Nat.mul_le_mul_left _ (need_le _ _))

def BatchCost (c C : ℕ) : Prop :=
  ∀ {m n p k h : ℕ} (R : Replicator m n p k c), m ≤ 2^k → k ≤ p → h ≤ p →
    ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
      Computes (R.batch (A:=A) h) (C * 2^k * (width A+p+1))
        (C * (p + Nat.clog 2 (width A) + 1))

end HexagonV2.Transport
