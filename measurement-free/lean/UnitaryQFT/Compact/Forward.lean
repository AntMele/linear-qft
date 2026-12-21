import UnitaryQFT.Compact.Levels

/-! The total number of slots processed over all levels is less than twice the initial width. This also pays for reading the payload and the final validity bits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}

open LinearQFT.Expanders


open Code

def rate (d b : ℕ) := 2*moving d b + 10000*(d+1)

theorem rate_large (d b : ℕ) : 14 ≤ rate d b := by unfold rate;omega

namespace Network

def charge (r : Network) (p w : ℕ) :=
  r.slotsAt p * rate 1024 r.bits * (r.steps p+w+1)

theorem tail_charge (r : Network) (u w : ℕ) :
    4*r.charge u w ≤ r.charge (u+1) w := by
  unfold charge
  rw [slots_step,mul_assoc 4,mul_assoc 4]
  simp only [← mul_assoc]
  apply Nat.mul_le_mul_left
  unfold steps
  omega

theorem base_charge (r : Network) (u w : ℕ) :
    6*(r.slotsAt u + r.slotsAt u*w) ≤ r.charge u w := by
  have hx := rate_large 1024 r.bits
  unfold charge
  rw [mul_assoc (r.slotsAt u)]
  calc
    _ = r.slotsAt u * (6 * (w+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

theorem pack_charge (r : Network) (p w : ℕ) :
    r.slotsAt p + r.slotsAt p*w +
      r.slotsAt (p+1)*moving 1024 r.bits*(r.steps p+w+1)
      ≤ r.charge (p+1) w := by
  have hs : r.slotsAt p ≤ r.slotsAt (p+1) := r.slots_mono (Nat.le_succ _)
  have hw := Nat.mul_le_mul_right w hs
  unfold charge rate
  have he : r.steps (p+1) = r.steps p + 2 := by unfold steps;omega
  rw [he]; ring_nf at hs hw ⊢;omega

def packCode (r : Network) (w u v : ℕ) :
    Code (pack (w:=w) r u v) (2*r.charge (u+v) w) := by
  induction v with
  | zero =>
    exact (read (r:=Sum.inr) (f:=pack (w:=w) r u 0) (by intro x i;rfl)
      (order (r.slotsAt u) w)).weaken ((r.base_charge u w).trans (by rw [Nat.add_zero];omega))
  | succ v ih =>
    let t := moveCode (r.ports (u+v)) r.bits (r.valid _) (r.steps (u+v)) w
    refine ((t.thenDo (order (r.slotsAt (u+v)) w) ih).same
      (v:=pack r u (v+1)) (by intro x;rfl)).weaken ?_
    have := r.pack_charge (u+v) w
    have := r.tail_charge (u+v) w
    rw [← Nat.add_assoc u v 1]
    omega

end Network

end Compact

end UnitaryQFT.Preprocessing.Wired
