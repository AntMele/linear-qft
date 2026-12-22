import UnitaryQFT.Gather.Budget
import UnitaryQFT.Gather.Random

/-! With a linear total bit budget, the Boolean circuit returns the ordered reduction of all requested samples. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g : ℕ}

variable (r : Reducer B) (c : Machine) (l : Codec A a) (u : Codec B b)
  (join : Code (fun z : B × B => r.join z.1 z.2) g)


open Select (slots)
variable {J D₀ : ℕ}

def factor (c : Machine) (J D₀ : ℕ) := overhead c * (4*J) * (J+D₀+4)

theorem linear (hp : 0 < p) (hJ : 0 < J) (hm : m ≤ J*slots p) (ha : a+b+g ≤ D₀*p) :
    cost c p a b g (height J p) m ≤ factor c J D₀ * 2^p := by
  have hh : height J p + p + a + b + g + 1 ≤ (J+D₀+4)*p := by
    have := height_le J p
    have := Nat.le_mul_of_pos_right J hp
    rw [add_mul,add_mul]; omega
  calc
    _ ≤ overhead c * 2^height J p * (height J p + p + a + b + g + 1) :=
      Gather.cost_le _ _ _ _ _ _ ((hm.trans (capacity_le J p)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    _ ≤ overhead c * 2^height J p * ((J+D₀+4)*p) := Nat.mul_le_mul_left _ hh
    _ = overhead c * (2^height J p * p) * (J+D₀+4) := by ring
    _ ≤ overhead c * (4*J * 2^p) * (J+D₀+4) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (volume hJ p))
    _ = _ := by unfold factor; ring

include join in
def generate (hp : 0 < p) (hJ : 0 < J) (hm : m ≤ J*slots p) (ha : a+b+g ≤ D₀*p) :
    Code (fun x : Bus m (c.size (2^height J p)) p A B =>
      collect r c l u p (height J p) x.1 x.2)
      (factor c J D₀ * 2^p) :=
  (collectCode r c l u join p (height J p) m).weaken (linear c hp hJ hm ha)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem generated (x : Data m p A) (h : total x ≤ J*slots p) :
    Tracks r x (produce c l p (height J p) x) (collect r c l u p (height J p) x) :=
  collected r c l u _ x (h.trans (capacity_le J p))

end Gather

end UnitaryQFT.Preprocessing.Wired
