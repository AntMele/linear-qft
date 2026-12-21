import UnitaryQFT.Select.Address

/-! For the far terms in the Taylor and inverse-power expansions we need fewer than a constant times 2^p/(p+2)^5 digit requests. The circuit uses O(2^p) gates including all temporary registers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}

variable {c : Machine}


def factor (c : Machine) := 23000000+6*c.constant

theorem Fits.final (h : Fits c m p d q v) :
    m*d+m*2^d + (6*(m*d) +
      (m*q+2^q*2^d + 6*(m*q+2^q*2^d)+secondCost c m q (2^d) (q+1) v))+
      m*(9*(700000*2^d*(d+1))+7) ≤ factor c*2^p := by
  have ht := (Nat.le_add_left _ _).trans h.count
  have hm : m*2^d ≤ 2^p :=
    (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans h.rows_le)).trans_eq h.volume
  have hr : m*(p+2) ≤ 2^q :=
    (Nat.mul_le_mul ht (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans h.few
  have hq : m*q ≤ 2^p := (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans h.rows_le)).trans
    ((Nat.mul_le_mul_left _ (show q ≤ 2^d from (Nat.le_add_right q 2).trans h.limit)).trans_eq
      h.volume)
  have he := h.split
  have hd : m*d ≤ 2^p := (Nat.mul_le_mul_left m (by omega : d ≤ p+2)).trans
    (hr.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb := h.forwardSize
  have hs := h.digitSize
  rw [h.volume,factor,add_mul 23000000]
  rw [add_mul 16000000] at hb
  omega

def shaped (s : ℕ) (h : Fits c m p d q v) :
    Code (extract (s:=s) (p:=p) (m:=m)) (factor c*2^p) := by
  have hp := h.split
  subst p
  let e := joinOrder (arr (wordOrder q) m) (arr (wordOrder (2^d)) (2^q))
  let t := (highCode s m q d).thenDo e (requested c q (2^d) h.wide h.count)
  let g := (lowCode s m q d).both t
  let y := joinOrder (arr (wordOrder d) m) (arr (wordOrder (2^d)) m)
  exact ((g.thenDo y (digitCode m d)).same (extracted q d)).weaken h.final

def linear (c : Machine) (s p m : ℕ) (h : allowance c*(m+1)*(p+2)^5 ≤ 2^p) :
    Code (extract (s:=s) (p:=p) (m:=m)) (factor c*2^p) :=
  shaped s (fits c h)

theorem multiselect :
    ∃ C : ℕ, ∀ s p m : ℕ, C*(m+1)*(p+2)^5 ≤ 2^p →
      Nonempty (Code (extract (s:=s) (p:=p) (m:=m)) (C*2^p)) := by
  obtain ⟨r⟩ := machine
  refine ⟨allowance r + factor r,fun s p m h => ⟨?_⟩⟩
  exact (linear r s p m ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_add_right _ _))).trans h)).weaken (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end Select

end UnitaryQFT.Preprocessing.Wired
