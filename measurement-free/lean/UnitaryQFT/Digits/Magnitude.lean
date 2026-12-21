import UnitaryQFT.Recenter.Inputs
import UnitaryQFT.Series.Circuit
import UnitaryQFT.Select.Parameters

/-! Read fractional digits from the most significant end. Padding never wraps the bit index. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Digits

open Calibration Calibration.Recenter BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a : ℕ}


def magnitude (t n h : ℕ) : Bool := decide (h < n) && t.testBit (n-1-h)

noncomputable def piece (t n h : ℕ) : ℂ :=
  if magnitude t n h then 1 / 2^(h+1) else 0

theorem digits {t : ℕ} (ht : t < 2^n) (hn : n ≤ v) :
    ∑ h ∈ range v, piece t n h = (t:ℂ)/2^n := by
  have hb := binary_prefix t n
  rw [Nat.mod_eq_of_lt ht] at hb
  have hc := congrArg (Nat.cast : ℕ → ℂ) hb
  push_cast at hc
  calc
    _ = ∑ h ∈ range n, piece t n h := by
      symm
      refine sum_subset (range_mono hn) fun h _ hh => ?_
      simp [piece,magnitude,show ¬h < n from fun h' => hh (mem_range.mpr h')]
    _ = ∑ h ∈ range n, (2:ℂ)^(n-1-h) * digit t (n-1-h) / 2^n := by
      refine sum_congr rfl fun h hh => ?_
      have hh' := mem_range.mp hh
      have hd : (2:ℂ)^n = 2^(n-1-h)*2^(h+1) := by
        rw [←pow_add, show n-1-h+(h+1) = n by omega]
      rw [piece,magnitude,digit_if,hd]
      cases he : t.testBit (n-1-h) <;> simp [hh']
      field_simp
    _ = _ := by
      rw [←sum_div,sum_range_reflect (fun a => (2:ℂ)^a * digit t a),hc]

def coordinate (z : Gaussian) (im : Bool) : ℤ := if im then z.im else z.re

theorem fits {z : Gaussian} (h : ‖z.val n‖ ≤ 1/4) (im : Bool) :
    (coordinate z im).natAbs < 2^n := by
  have hl : |(coordinate z im : ℝ) / 2^n| < 1 := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt h (by norm_num))
    cases im
    · simpa [Gaussian.val_re,coordinate] using Complex.abs_re_le_norm (z.val n)
    · simpa [Gaussian.val_im,coordinate] using Complex.abs_im_le_norm (z.val n)
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n),div_lt_one (by positivity)] at hl
  have he : (((coordinate z im).natAbs:ℕ):ℝ) < 2^n := by
    rwa [Int.cast_natAbs,Int.cast_abs]
  exact_mod_cast he

end Digits

end UnitaryQFT.Preprocessing.Wired
