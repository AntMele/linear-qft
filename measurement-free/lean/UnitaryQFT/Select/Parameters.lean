import UnitaryQFT.Select.Threshold

/-! The two table lookups together use a linear number of gates at the actual slot count. -/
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

open Filter Product.Cyclic.Fixed


theorem widths : ∀ᶠ p in atTop, (smallWidth p+2)^3 ≤ p ∧
    2^smallWidth p * (smallWidth p+2)^3 ≤ 2^p := by
  filter_upwards [paper_growth (17^3),growth (8*4^12),eventually_ge_atTop (1:ℕ)] with p h g hp
  have hh : (smallWidth p+2)^3 ≤ p := by
    calc
      _ ≤ (17*(Nat.log 2 p+2))^3 := Nat.pow_le_pow_left (by unfold smallWidth cutoff;omega) _
      _ ≤ _ := by
        rw [mul_pow]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 16))).trans h.le
  refine ⟨hh,(Nat.mul_le_mul (small_power hp) hh).trans ?_⟩
  rw [mul_assoc, ←pow_succ]
  exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_add_right p 2) 13).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 13 ≤ 16)))).trans g.le

theorem quota_room (hp : 5 ≤ p) (h : (p+2)^16 < 2^p) :
    (quota p + 1)*(p+2)^6 ≤ 3*2^p := by
  have := quota_bound (p:=p) (by omega)
  have := (Nat.pow_le_pow_right (by omega : 0 < p+2) (by decide : 6 ≤ 16)).trans h.le
  rw [add_mul,one_mul]
  omega

theorem sized (c : Machine) :
    ∀ᶠ p in atTop, Ready c (slots p) (3+p) (smallWidth p) (quota p) := by
  let L := 32*allowance c*(c.ratio+1)
  filter_upwards [widths, growth 1, eventually_ge_atTop 5, eventually_ge_atTop L] with p h hg hp hl
  rw [one_mul] at hg
  have hc : c.size (quota p) ≤ c.ratio*(quota p+1) := by
    apply (Encoder.width_le _ _).trans
    unfold Machine.ratio;ring_nf;omega
  refine ⟨Nat.add_pos_left (slots_pos p) _,large_space hp,?_,h.1.trans (by omega),
    h.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  calc
    _ ≤ allowance c*((c.ratio+1)*(quota p+1))*(2*(p+2))^5 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by rw [add_mul,one_mul];omega))
        (Nat.pow_le_pow_left (by omega) _)
    _ = L * ((quota p + 1)*(p+2)^5) := by unfold L;ring
    _ ≤ (p+2) * ((quota p + 1)*(p+2)^5) := Nat.mul_le_mul_right _ (by omega)
    _ = (quota p + 1)*(p+2)^6 := by ring
    _ ≤ _ := (quota_room hp hg).trans (by rw [pow_add];omega)

def sampler (c : Machine) (m p d k : ℕ) (h : Ready c m p d k) :
    Code (hybrid (m:=m) (p:=p) (d:=d) c k) (hybridFactor c * 2^p) :=
  (hybridCode c m p d k h.limit).weaken h.charge

end Select

end UnitaryQFT.Preprocessing.Wired
