import UnitaryQFT.Replicate.Stage

/-! The two lists shrink geometrically. The total cost is linear in the capacity times the record width and address length. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Replicate

open BitPlans BitPlans.Code Compact

variable (c : Machine) {m n p a k w L : ℕ}

def factor (L : ℕ) := (c.constant*(L+1)+7+7*c.ratio)*L

theorem route_le (hn : 0 < n) (hm : m+n ≤ L*2^k) (w : ℕ) :
    routeCost c m n w ≤ factor c L * 2^k * (k+w+1) := by
  have hh : m+n ≤ 2^(k+L) := by
    rw [pow_add,mul_comm]
    exact hm.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=L)).le)
  have hc : k+L+w+1 ≤ (L+1)*(k+w+1) := by ring_nf;omega
  have ha := c.bound w (by omega) hh
  have hb := c.size_le hn
  have hu : m ≤ L*2^k := by omega
  have hv : c.size n ≤ c.ratio*(L*2^k) := hb.trans (Nat.mul_le_mul_left _ (by omega))
  unfold routeCost
  calc
    _ ≤ c.constant*(L*2^k)*((L+1)*(k+w+1)) +
        7*((L*2^k)+(L*2^k)*w) + 7*(c.ratio*(L*2^k)+c.ratio*(L*2^k)*w) := by
      gcongr
      exact ha.trans (by gcongr)
    _ ≤ _ := by unfold factor;ring_nf;omega

def capacity (c : Machine) := 4*c.ratio+8
def scale (c : Machine) := 20000000 * (c.ratio+1) + 2 * factor c (capacity c)

theorem side_le (h : m ≤ (c.ratio+1)*2^(k+1)) (p a : ℕ) :
    sideCost c m k p a ≤ scale c * 2^k * (k+p+a+1) := by
  rw [pow_succ] at h
  have hn := c.size_le (show 0 < 2^k by positivity)
  have h₁ : m + 2^k ≤ capacity c * 2^k := by
    unfold capacity
    ring_nf at h ⊢
    omega
  have h₂ : m+(c.size (2^k)+c.size (2^k))+2^(k+1) ≤ capacity c * 2^k := by
    unfold capacity; rw [pow_succ]
    ring_nf at h ⊢
    omega
  have h₃ := route_le c (by positivity) h₁ (p+a)
  have h₄ := route_le c (by positivity) h₂ (p+a)
  dsimp only [sideCost,partialCost,pitch,steps,scale]
  have hp := Nat.mul_le_mul_right p h
  have ha := Nat.mul_le_mul_right a h
  have hp' := Nat.mul_le_mul_right p hn
  have ha' := Nat.mul_le_mul_right a hn
  ring_nf at h hn hp ha hp' ha' h₃ h₄ ⊢
  omega

theorem leaf_le (h : m ≤ (c.ratio+1)*2^0) (p a : ℕ) :
    partialCost c m 0 p a ≤ scale c * (p+a+1) := by
  have hh : m+2^0 ≤ capacity c * 2^0 := by unfold capacity; simp at h ⊢; omega
  have hr := route_le c (by positivity) hh (p+a)
  have hp := Nat.mul_le_mul_right p h
  have ha := Nat.mul_le_mul_right a h
  dsimp only [partialCost,pitch,steps,scale]
  ring_nf at h hp ha hr ⊢
  omega

theorem cost_le (k : ℕ) (p a : ℕ) (h : m ≤ (c.ratio+1)*2^k) :
    cost c p a k m ≤ scale c * 2^k * (k+p+a+1) := by
  induction k generalizing m with
  | zero => simpa [cost] using leaf_le c h p a
  | succ k ih =>
    rw [cost]
    have hn := c.size_le (show 0 < 2^k by positivity)
    have hh := ih (m:=c.size (2^k)) (hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    refine (Nat.add_le_add (side_le c h p a) hh).trans ?_
    rw [pow_succ]; ring_nf;omega

end Replicate

end UnitaryQFT.Preprocessing.Wired
