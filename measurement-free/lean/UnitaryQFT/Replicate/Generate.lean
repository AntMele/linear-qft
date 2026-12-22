import UnitaryQFT.Replicate.Budget
import UnitaryQFT.Select.Threshold
import UnitaryQFT.Select.Shape

/-! Copy all selected rows with their ranks. At a fixed multiple of the Taylor cutoff, both the gate count and the space are linear in the target precision. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Replicate

open BitPlans BitPlans.Code Compact
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g : ℕ}

variable (l : Codec A a) (c : Machine)


open Select (slots slots_pos slots_space)
variable {J D₀ : ℕ}

def height (J p : ℕ) := Nat.clog 2 (J * slots p)
def bound (c : Machine) (J D₀ : ℕ) := scale c * (4*J) * (J+D₀+4)

theorem capacity_le (J p : ℕ) : J*slots p ≤ 2^height J p :=
  Nat.le_pow_clog (by decide) _

theorem height_le (J p : ℕ) : height J p ≤ J + (p+1) := by
  rw [height,Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_add,pow_succ]
  refine Nat.mul_le_mul Nat.lt_two_pow_self.le ?_
  have := Nat.div_le_self (2^p) p
  have hh : 0 < 2^p := by positivity
  unfold slots;omega

theorem volume (hJ : 0 < J) (p : ℕ) :
    2^height J p * p ≤ (4*J) * 2^p := by
  have h := Select.power_le (Nat.mul_pos hJ (slots_pos p))
  refine (Nat.mul_le_mul_right p h).trans ?_
  calc
    _ = (2*J) * (slots p * p) := by ring
    _ ≤ (2*J) * (2 * 2^p) := Nat.mul_le_mul_left _ (slots_space p)
    _ = _ := by ring

theorem linear (hp : 0 < p) (hJ : 0 < J) (hm : m ≤ J*slots p) (ha : a ≤ D₀*p) :
    cost c p a (height J p) m ≤ bound c J D₀ * 2^p := by
  have hh : height J p + p + a + 1 ≤ (J+D₀+4)*p := by
    have := height_le J p
    have := Nat.le_mul_of_pos_right J hp
    rw [add_mul,add_mul]; omega
  calc
    _ ≤ scale c * 2^height J p * (height J p + p + a + 1) :=
      cost_le _ _ _ _ ((hm.trans (capacity_le J p)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    _ ≤ scale c * 2^height J p * ((J+D₀+4)*p) := Nat.mul_le_mul_left _ hh
    _ = scale c * (2^height J p * p) * (J+D₀+4) := by ring
    _ ≤ scale c * (4*J * 2^p) * (J+D₀+4) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (volume hJ p))
    _ = _ := by unfold bound; ring

def generate (hp : 0 < p) (hJ : 0 < J) (hm : m ≤ J*slots p) (ha : a ≤ D₀*p) :
    Code (produce (m:=m) c l p (height J p)) (bound c J D₀ * 2^p) :=
  (produceCode l c p (height J p) m).weaken (linear c hp hJ hm ha)

omit [Fintype A] [DecidableEq A] in
theorem generated (x : Data m p A) (h : total x ≤ J*slots p) :
    Copies x (produce c l p (height J p) x) :=
  correct c l _ x (h.trans (capacity_le J p))

end Replicate

end UnitaryQFT.Preprocessing.Wired
