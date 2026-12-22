import UnitaryQFT.Gather.Return

/-! The extra gates for the reverse pass are bounded by a constant times the capacity times the instruction width. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D T : Type} {m n b a d i k p w g : ℕ}
  {x : Data m p A} {y : Data n p A} {z : Data k p A}


variable (c : Machine)
def overhead (c : Machine) := 4 * (Replicate.scale c + 20000000*(c.ratio+1) +
  Replicate.factor c (capacity c))

theorem leaf_budget (h : m ≤ (c.ratio+1)*2^0) (p a b g : ℕ) :
    leafCost c m p a b ≤ overhead c * (p+a+b+g+1) := by
  have hh : m+1 ≤ capacity c * 2^0 := by unfold Replicate.capacity; simp at h ⊢; omega
  have hr := route_le c (by decide : 0 < 1) hh b
  have ha := c.size_le (show 0 < 1 by decide)
  have he : m + c.size 1 ≤ 2*(c.ratio+1) := by norm_num at h ha;omega
  have hv := Nat.mul_le_mul_right (p+a+b+1) he
  unfold overhead leafCost
  ring_nf at hv hr ⊢
  omega

set_option maxHeartbeats 1000000 in
theorem return_budget (h : m ≤ (c.ratio+1)*2^(k+1)) (p a b g : ℕ) :
    signals c m k p a b + inside c m k p a b g +
      1000000*(m+c.size (2^k))*(p+a+b+g+1) ≤ overhead c * 2^k * (k+p+a+b+g+1) := by
  have hn := c.size_le (show 0 < 2^k by positivity)
  have hu := c.size_le (show 0 < 2^(k+1) by positivity)
  have hs := side_le c h p a
  have ht := Replicate.cost_le c k p a
    (hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have hp : partialCost c m k p a ≤ sideCost c m k p a := by
    dsimp only [sideCost];omega
  rw [pow_succ] at h hu
  have h₁ : m + 2^k ≤ capacity c * 2^k := by
    unfold Replicate.capacity
    ring_nf at h ⊢;omega
  have h₂ : Width m (c.size (2^k))+2^(k+1) ≤ capacity c * 2^k := by
    unfold Replicate.capacity Width; rw [pow_succ]
    ring_nf at h hn ⊢;omega
  have h₃ := route_le c (by positivity) h₁ b
  have h₄ := route_le c (by positivity) h₂ b
  have hl : m+c.size (2^k)+c.size (2^(k+1)) ≤ 6*(c.ratio+1)*2^k := by
    ring_nf at h hn hu ⊢
    omega
  have hv := Nat.mul_le_mul_right (p+a+b+g+1) hl
  dsimp only [signals,inside,overhead]
  ring_nf at hs ht h₃ h₄ hv ⊢
  omega

theorem cost_le (k : ℕ) (p a b g : ℕ) (h : m ≤ (c.ratio+1)*2^k) :
    cost c p a b g k m ≤ overhead c * 2^k * (k+p+a+b+g+1) := by
  induction k generalizing m with
  | zero => simpa [cost] using leaf_budget c h p a b g
  | succ k ih =>
    rw [cost]
    have hn := c.size_le (show 0 < 2^k by positivity)
    have hh := ih (m:=c.size (2^k)) (hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    refine (Nat.add_le_add (return_budget c h p a b g) hh).trans ?_
    rw [pow_succ];ring_nf;omega

end Gather

end UnitaryQFT.Preprocessing.Wired
