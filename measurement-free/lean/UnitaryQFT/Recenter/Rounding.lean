import UnitaryQFT.Recenter.Root

/-! Rounding t once, after subtracting the very same center used
to build the coefficient table. Both coordinates are signed. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}


def roundDown (z : Gaussian) (k : ℕ) : Gaussian := ⟨z.re >>> k,z.im >>> k⟩

theorem floor_bounds (x : ℤ) (k : ℕ) :
    (↑(x >>> k):ℝ)*2^k ≤ x ∧ (x:ℝ) ≤ (↑(x >>> k)+1)*2^k := by
  rw [Int.shiftRight_eq_div_pow]
  exact ⟨by exact_mod_cast Int.ediv_mul_le x (by positivity : (2:ℤ)^k ≠ 0),
    by exact_mod_cast (Int.lt_ediv_add_one_mul_self x (by positivity : 0 < (2:ℤ)^k)).le⟩

theorem one_floor (x : ℤ) (k m : ℕ) :
    |(x:ℝ)/2^(m+k) - ↑(x >>> k)/2^m| ≤ 1/2^m := by
  obtain ⟨hl,hu⟩ := floor_bounds x k
  rw [add_comm m k,pow_add,←div_div,←sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^m)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he := (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr hl
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  linarith [(div_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr hu]

theorem rounding (z : Gaussian) (k m : ℕ) :
    ‖z.val (m+k) - (roundDown z k).val m‖ ≤ 2/2^m := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Gaussian.val_re,Gaussian.val_im,roundDown]
  exact (add_le_add (one_floor z.re k m) (one_floor z.im k m)).trans_eq (by ring)

def prec (p : ℕ) := 2^p+128*p+2
def high (s p : ℕ) := Root.bits s (prec p) + 1

def align (s p : ℕ) (u l : Gaussian) : Gaussian :=
  u.sub (l.scale (high s p - centerBits s p))

def truncate (s p : ℕ) (u l : Gaussian) : Gaussian :=
  roundDown (align s p u l) (high s p - 96*p - 2^p)

theorem aligned (s p : ℕ) (u l : Gaussian) :
    (align s p u l).val (high s p - 96*p) =
      ((2^p:ℕ):ℂ)^96 * (u.val (high s p) - l.val (centerBits s p)) := by
  have hp : 0 < 2^p := by positivity
  have hl : centerBits s p ≤ high s p := by unfold centerBits high Root.bits prec; omega
  have hw : 96*p ≤ high s p := by unfold high Root.bits prec; omega
  have he : (align s p u l).val (high s p) = u.val (high s p) - l.val (centerBits s p) := by
    rw [align,Gaussian.val_sub]
    congr 1
    conv => lhs; arg 2; rw [←Nat.add_sub_of_le hl]
    rw [Gaussian.val_scale]
  rw [←he,Gaussian.val,Gaussian.val]
  push_cast
  rw [←pow_mul,mul_comm p 96]
  conv => rhs; rhs; rhs; rw [←Nat.add_sub_of_le hw,pow_add]
  field_simp

theorem approximation (hs : 2 ≤ s) (p : ℕ) :
    ‖t s p - (truncate s p (Root.approximate s (prec p)) (dyadic s p)).val (2^p)‖ ≤
      3/2^(2^p) := by
  let z := align s p (Root.approximate s (prec p)) (dyadic s p)
  have hw : 2^p ≤ high s p - 96*p := by unfold high Root.bits prec; omega
  have ht := rounding z (high s p - 96*p - 2^p) (2^p)
  rw [Nat.add_sub_of_le hw,aligned] at ht
  let X := ((2^p:ℕ):ℂ)^96 * (Root.point s (prec p) - z₀ s p)
  have he : ‖t s p - X‖ ≤ 1/2^(2^p) := by
    unfold X
    rw [t,difference,←mul_sub,sub_sub_sub_cancel_right,
      norm_mul,norm_pow,Complex.norm_natCast,norm_sub_rev]
    push_cast
    refine (mul_le_mul_of_nonneg_left (Root.accuracy hs (prec p)) (by positivity)).trans ?_
    rw [←pow_mul,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold prec; omega)
  refine (norm_sub_le_norm_sub_add_norm_sub _ X _).trans ?_
  exact (add_le_add he ht).trans_eq (by ring)

end UnitaryQFT.Preprocessing.Calibration.Recenter
