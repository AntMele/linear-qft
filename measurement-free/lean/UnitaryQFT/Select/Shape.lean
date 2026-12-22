import UnitaryQFT.Select.Sparse

/-! Use blocks of roughly (p+2)^3 bits in a table of 2^p bits. The space in the second sort is reduced by another factor of at least (p+2)^2. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}


structure Fits (c : Machine) (m p d q v : ℕ) : Prop where
  split : q+d = p
  lower_width : (p+2)^3 ≤ 2^d
  upper_width : 2^d ≤ 2*(p+2)^3
  count : c.size m + m ≤ 2^v
  few : 2^v*(p+2)^2 ≤ 2^q

def depth (p : ℕ) := Nat.clog 2 ((p+2)^3)
def head (p : ℕ) := p-depth p
def level (p : ℕ) := head p - Nat.clog 2 ((p+2)^2)

theorem power_le {x : ℕ} (h : 0 < x) : 2^Nat.clog 2 x ≤ 2*x := by
  cases hx : Nat.clog 2 x with
  | zero => rw [pow_zero]; omega
  | succ k =>
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
      (by rw [hx];omega)).le

def allowance (c : Machine) := 4*(c.ratio+1)

theorem fits (c : Machine) (h : allowance c*(m+1)*(p+2)^5 ≤ 2^p) :
    Fits c m p (depth p) (head p) (level p) := by
  let k := Nat.clog 2 ((p+2)^2)
  have hd : 2^depth p ≤ 2*(p+2)^3 := power_le (by positivity)
  have hk : 2^k ≤ 2*(p+2)^2 := power_le (by positivity)
  have hw : (c.ratio+1)*(m+1)*2^(depth p+k) ≤ 2^p := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hd hk)).trans
      ((by unfold allowance;ring : (c.ratio+1)*(m+1)*(2*(p+2)^3*(2*(p+2)^2)) =
        allowance c*(m+1)*(p+2)^5).le.trans h)
  have hdk : depth p+k ≤ p :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < (c.ratio+1)*(m+1))).trans hw)
  have hl : level p + (depth p+k) = p := by unfold level head;unfold k at *;omega
  have hh : level p + k = head p := by unfold level head;unfold k at *;omega
  refine ⟨by unfold head;omega,Nat.le_pow_clog (by decide) _,hd,?_,?_⟩
  · have hs : c.size m ≤ c.ratio*(m+1) := by
      apply (Encoder.width_le _ _).trans
      unfold Machine.ratio;ring_nf;omega
    refine le_trans (b:=(c.ratio+1)*(m+1)) (by rw [add_mul,one_mul];omega) ?_
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(depth p+k))
    rw [←pow_add,hl];exact hw
  · exact (Nat.mul_le_mul_left (2^level p) (Nat.le_pow_clog (by decide : 1 < 2) _)).trans_eq
      ((pow_add 2 (level p) k).symm.trans (congrArg (fun x => 2^x) hh))

variable {c : Machine}

theorem Fits.small (h : Fits c m p d q v) : v ≤ q :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (p+2)^2)).trans h.few)

theorem Fits.rows_le (h : Fits c m p d q v) : c.size m + m ≤ 2^q :=
  h.count.trans (Nat.pow_le_pow_right (by decide) h.small)

theorem Fits.wide (h : Fits c m p d q v) : m+2^q ≤ 2^(q+1) := by
  have := h.rows_le
  rw [pow_succ];omega

end Select

end UnitaryQFT.Preprocessing.Wired
