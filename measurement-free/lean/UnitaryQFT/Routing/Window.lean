import UnitaryQFT.Routing.Budget
import UnitaryQFT.Digits.Linear

/-! A fixed number of extra address bits suffices for all the slots produced by replication. The same choice bounds the sum of the positions of all the requested digits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


variable {J r : ℕ} {c : Machine}

def scale (c : Machine) (J : ℕ) := c.ratio*(4*J)

theorem volume_bound (c : Machine) (hJ : 0 < J) (p : ℕ) :
    Events.slots c J p * p ≤ scale c J * 2^p := by
  calc
    _ ≤ c.ratio * 2^Replicate.height J p * p :=
      Nat.mul_le_mul_right _ (c.size_le (by positivity))
    _ ≤ _ := by
      rw [mul_assoc,scale,mul_assoc]
      exact Nat.mul_le_mul_left _ (Replicate.volume hJ p)

def shift (c : Machine) (J : ℕ) := Nat.clog 2 (2*scale c J) + 1

structure Window (c : Machine) (n p w : ℕ) : Prop where
  more : p+1 ≤ w
  enough : n ≤ Select.slots w
  table : Select.Ready c (Select.slots w) (3+(0+w)) (3+(Select.cutoff w+Select.cutoff w)) (Select.quota w)

theorem Window.space (hw : Window c n p w) : 3*2^p ≤ 2*2^w := by
  have ha := Nat.pow_le_pow_right (n:=2) (by decide) hw.more
  rw [pow_succ] at ha
  omega

open Filter

theorem sufficient (c : Machine) (hJ : 0 < J) :
    ∀ᶠ p in atTop, Window c (Events.slots c J p) p (p+shift c J) ∧
      Events.slots c J p ≤ 2^(2*p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Digits.available c)
  filter_upwards [eventually_ge_atTop (shift c J),eventually_ge_atTop N] with p hp hn
  let r := shift c J
  have hr : 1 ≤ r := by unfold r shift;omega
  have hf : 2*scale c J ≤ 2^r :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hl : Events.slots c J p * (p+r) ≤ 2^(p+r) := by
    calc
      _ ≤ Events.slots c J p * (p+p) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)
      _ = 2*(Events.slots c J p * p) := by ring
      _ ≤ 2*(scale c J * 2^p) := Nat.mul_le_mul_left _ (volume_bound c hJ p)
      _ = 2^p*(2*scale c J) := by ring
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ hf
  have hv : 0 < p+r := by omega
  refine ⟨⟨by omega,?_,hN _ (by omega) (by simp)⟩,?_⟩
  · exact (Nat.le_div_iff_mul_le hv).mpr hl |>.trans (Nat.le_succ _)
  · exact ((Nat.le_mul_of_pos_right _ hv).trans hl).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp only [r];omega))

end Routing

end UnitaryQFT.Preprocessing.Wired
