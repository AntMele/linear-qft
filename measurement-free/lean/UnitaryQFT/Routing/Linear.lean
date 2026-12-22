import UnitaryQFT.Routing.Combine

/-! Every row and every occupied or empty slot has logarithmic width. The total width of both arrays is linear in the dyadic size. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}

open Wires
variable {c : Machine} {J r : ℕ}

def combined (c : Machine) (J : ℕ) := 2*J+scale c J + 1
def capacityCost (c : Machine) (J : ℕ) := 4*combined c J + 1
def runningCost (c : Machine) (J d : ℕ) :=
  (linePrice d+2000)*(2*J) + registerCost*scale c J +
    160000000*capacityCost c J + extras c J
def middleCost (c : Machine) (J d : ℕ) :=
  76*((Drawing.fee d+55)*(2*J) + (runningCost c J d + 700000000*capacityCost c J)) + 950000
def factor (c : Machine) (J d : ℕ) := 891*middleCost c J d + 129

namespace Fits

theorem packedRows (f : Fits c J m p s t) : m*p ≤ (2*J)*2^p := by
  calc
    _ ≤ J*Select.slots p * p := Nat.mul_le_mul_right _ (by have := f.count;omega)
    _ = J*(Select.slots p*p) := mul_assoc _ _ _
    _ ≤ J*(2*2^p) := Nat.mul_le_mul_left _ (Select.slots_space p)
    _ = _ := by ring

theorem packed (f : Fits c J m p s t) :
    bulk m (Events.slots c J p) p (s+t) ≤ capacityCost c J * 2^p := by
  have hr := f.packedRows
  have hs := volume_bound c f.positive p
  have ht := Nat.lt_two_pow_self (n:=p)
  have he : (m+Events.slots c J p+1)*p ≤ combined c J*2^p := by
    simp only [combined,add_mul,one_mul];omega
  have hu : p+(s+t)+2 ≤ 4*p := by have := f.grid;omega
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _).trans ?_
  rw [mul_left_comm,capacityCost,add_mul _ _ (2^p),one_mul,mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _

theorem running (f : Fits c J m p s t) (d : ℕ) :
    work c J d m p (s+t) ≤ runningCost c J d * 2^p := by
  unfold work runningCost
  conv_rhs => rw [add_mul,add_mul,add_mul,mul_assoc (linePrice d+2000),mul_assoc registerCost,
    mul_assoc 160000000]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ f.packedRows) (Nat.mul_le_mul_left _ (volume_bound c f.positive p)))
    (Nat.mul_le_mul_left _ f.packed)) le_rfl

theorem middle (f : Fits c J m p s t) (d : ℕ) :
    midSize c J d m p (s+t) ≤ middleCost c J d * 2^p := by
  unfold midSize middleCost
  conv_rhs => rw [add_mul,mul_assoc,add_mul,add_mul (runningCost _ _ _),mul_assoc 700000000,
    mul_assoc (Drawing.fee d+55)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ f.packedRows) (Nat.add_le_add (f.running d)
      (Nat.mul_le_mul_left _ f.packed)))) (Nat.le_mul_of_pos_right _ (by positivity))

theorem linear (f : Fits c J m p s t) (d : ℕ) :
    891*midSize c J d m p (s+t)+129 ≤ factor c J d*2^p := by
  rw [factor,add_mul,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (f.middle d))
    (Nat.le_mul_of_pos_right _ (by positivity))

end Fits

end Routing

end UnitaryQFT.Preprocessing.Wired
