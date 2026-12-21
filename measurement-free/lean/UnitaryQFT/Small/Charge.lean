import UnitaryQFT.Small.Chunk

/-! The acceptance threshold is a sum of short nonnegative integers. All partial sums fit in twice the address width plus fourteen bits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Series Inner Voting.Sort
open scoped Real
variable {w h n t m s d a b K : ℕ}

local notation "D" => (14+2*t)
local notation "K₀" => (2^m)
set_option maxHeartbeats 1300000


def amount (q : Query w t m) (i : Fin K₀) :=
  gap w (q.2.1 i).1.val (q.2.1 i).2.val +
  ((q.2.2.1 i).val+(q.2.2.2 i).val+2)

def feeUnit (w t : ℕ) := 3+2*t+2*(logSize w+6)

def earned (q : Query w t m) :=
  ∑ i : Fin K₀, if i.val < q.1.val+1 then amount q i else 0

def due (q : Query w t m) := m +
  ∑ i : Fin K₀, if i.val < q.1.val+1 then feeUnit w t else 0

def debit (q : Query w t m) := earned q - due q

theorem debit_eq (q : Query w t m) (h : ℕ) :
    debit q = (tailParts w h t).left m (q.1.val+1) q.2 := by
  have he : due q = Parts.fee w t m (q.1.val+1) := by
    have := ZMod.val_lt q.1
    unfold due Parts.fee
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < q.1.val+1 then feeUnit w t else 0),←sum_filter]
    have hi : (range K₀).filter (· < q.1.val+1) = range (q.1.val+1) := by
      ext; simp;omega
    rw [hi,sum_const,card_range,smul_eq_mul]
    rfl
  unfold debit earned Parts.left Parts.exponent digitPower
  rw [he,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp [amount,tailParts]

theorem width_eq (hw : 2^t = w) : 2^D = 16384*w*w := by
  rw [pow_add,two_mul,pow_add,hw]
  ring

theorem width_room (hw : 2^t = w) : 256*w+2 < 2^D := by
  rw [width_eq hw]
  have hw' : 0 < w := hw ▸ (by positivity : 0 < (2:ℕ)^t)
  nlinarith

theorem amt_bound (hw : 2^t = w) (hd : logSize w = t+1)
    (q : Query w t m) (i : Fin K₀) : amount q i ≤ 259*w := by
  have h₁ := ZMod.val_lt (q.2.2.1 i)
  have h₂ := ZMod.val_lt (q.2.2.2 i)
  have ht : 2^(logSize w+6) = 128*w := by rw [hd,add_assoc,pow_add,hw];ring
  have h₁' := h₁.trans_eq ht
  have h₂' := h₂.trans_eq ht
  unfold amount gap
  omega

theorem fee_bound (hw : 2^t = w) (hd : logSize w = t+1) : feeUnit w t ≤ 21*w := by
  have hh : t < w := hw ▸ Nat.lt_two_pow_self
  unfold feeUnit
  omega

theorem sum_fits {f : Query w t m → Fin K₀ → ℕ} (hw : 2^t = w) (hm : m ≤ t)
    (hf : ∀ q i, f q i ≤ 259*w) (q : Query w t m) :
    m + (∑ i : Fin K₀, if i.val < q.1.val+1 then f q i else 0) < 2^D := by
  have hx : (∑ i : Fin K₀, if i.val < q.1.val+1 then f q i else 0) ≤ K₀*(259*w) := by
    simpa using sum_le_sum (s:=univ) (g:=fun _ : Fin K₀ => 259*w)
      (f:=fun i => if i.val < q.1.val+1 then f q i else 0)
      (fun i _ => by dsimp only; split; exact hf q i; omega)
  have hk : 2^m ≤ w := (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans_eq hw
  have hh : t < w := hw ▸ Nat.lt_two_pow_self
  rw [width_eq hw]
  nlinarith [Nat.mul_le_mul_right (259*w) hk]

end Small

end UnitaryQFT.Preprocessing.Wired
