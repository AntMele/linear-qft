import UnitaryQFT.Digits.Port

/-! The program has a fixed gate budget on every input. Its answers agree with the signed digits whenever the two sums fit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Digits

open Calibration Calibration.Recenter BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a : ℕ}


def constant (c : Machine) := 18000000+8*Select.hybridFactor c

theorem charge (c : Machine) (hp : p = s+w)
    (h : Select.Ready c m (3+(s+w)) (3+(r+r)) k) :
    bill c m p s w r ≤ constant c * 2^p := by
  have hw : 3+(r+r)+2 ≤ 3+(s+w)+2 :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans h.short
  have hs : 2^(3+(r+r)) ≤ 8*2^p := by
    rw [hp,show (8:ℕ) = 2^3 by decide, ←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2^(3+(s+w)) = 8*2^p := by rw [hp,pow_add];norm_num
  have hb := (Nat.mul_le_mul_right _ (Nat.le_add_right m k)).trans h.size
  rw [he] at hb
  have hl := (Nat.mul_le_mul_left m hw).trans hb
  rw [←hp] at hb
  have hq : m*p = m*s+m*w := by rw [hp,mul_add]
  simp only [bill,supplyCost,width,he,constant]
  simp only [mul_left_comm m 930000,mul_left_comm m 22000]
  simp only [mul_add,add_mul,mul_one] at hb hl ⊢
  rw [←mul_assoc (Select.hybridFactor c) 8, mul_comm _ 8]
  omega

def linear (c : Machine) (t : Data) (m p s w r k : ℕ) (hp : p = s+w)
    (h : Select.Ready c m (3+(s+w)) (3+(r+r)) k) :
    Code (answers (m:=m) (p:=p) c t s w r k) (constant c * 2^p) :=
  (program c t m p s w r k h).weaken (charge c hp h)

open Filter Select

theorem available (c : Machine) :
    ∀ᶠ p in atTop, ∀ {s w : ℕ}, p = s+w →
      Select.Ready c (slots p) (3+(s+w)) (3+(Select.cutoff p+Select.cutoff p)) (quota p) := by
  filter_upwards [sized c] with p hp s w h
  rw [←h,←two_mul]
  exact hp

end Digits

end UnitaryQFT.Preprocessing.Wired
