import UnitaryQFT.Multiplicity.Validate

/-! For the chosen number of groups the sort and every bit selection together cost O(P), where P = 2^p. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}


structure Ready (c : Compact.Machine) (g K p d : ℕ) : Prop where
  groups : g = 2^d
  size : Sampling.Budget p K
  few : Select.allowance c*(g+1)*(p+2)^6 ≤ 2^p

def width (K : ℕ) := Nat.clog 2 K

theorem covers (K : ℕ) : K ≤ 2^width K := Nat.le_pow_clog (by decide : 1 < 2) K


theorem Ready.narrow (h : Ready c g K p d) : width K ≤ p :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h.size.limit

theorem Ready.room (h : Ready c g K p d) : g*(p+2)^3 ≤ 2^p := by
  refine le_trans ?_ h.few
  have ha : 1 ≤ Select.allowance c := by unfold Select.allowance;omega
  exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by omega) (by decide))

theorem Ready.limit (h : Ready c g K p d) : g ≤ 2^p :=
  le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h.room

theorem Ready.lookup (h : Ready c g K p d) :
    Select.allowance c*(g+1)*(width K+2)^5 ≤ 2^width K := by
  apply Nat.le_of_mul_le_mul_left _ h.size.positive
  calc
    _ ≤ p*(Select.allowance c*(g+1)*(p+2)^5) := by gcongr; exact h.narrow
    _ ≤ Select.allowance c*(g+1)*(p+2)^6 := by ring_nf;omega
    _ ≤ 2^p := h.few
    _ ≤ p*K := h.size.lower
    _ ≤ _ := Nat.mul_le_mul_left p (covers K)

def factor (c : Compact.Machine) := 13000000 + 40*Select.factor c

set_option maxHeartbeats 1500000 in
theorem cost_le (h : Ready c g K p d) : cost c g K p d (width K) ≤ factor c*2^p := by
  have hw := h.narrow
  have hk : 0 < K := by
    have := h.size.lower
    exact Nat.pos_of_ne_zero (by intro he; simp [he] at this)
  have he : 2^width K ≤ 2*K := Select.power_le hk
  have hd : d ≤ p := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.groups.symm.le.trans h.limit)
  calc
    _ ≤ 2000000*(g*(p+2)^3+K*p+K+p+1)+18*Select.factor c*(K*p) := by
      unfold cost balanceCost priceCheck lookupCost price sorting Order.mergePrice Order.price
        sumCost Slot.cost Slot.width
      grw [he,hw,hd]
      ring_nf;omega
    _ ≤ _ := by
      have hh := Nat.mul_le_mul_left (18*Select.factor c) h.size.upper
      have hu := h.size.upper
      have := h.size.limit
      have hsmall := h.room
      have := Nat.lt_two_pow_self (n:=p)
      unfold factor
      ring_nf at hsmall hh hu ⊢
      omega

def linear (h : Ready c g K p d) :
    Code (valid (p:=p) (K:=K) h.groups (width K)) (factor c*2^p) :=
  (verify h.groups h.limit h.size.limit h.lookup).weaken (cost_le h)

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
