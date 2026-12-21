import UnitaryQFT.Recenter.Bounds

/-! The inverse-power circuit reads the digits of U and t. The
constant coefficient needs the overlap estimate. For every other
coefficient the bound on the Horner rows suffices. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

def centerBits (s p : ℕ) := Root.bits s (128*p)+1
def dyadic (s p : ℕ) := Root.approximate s (128*p)

noncomputable section

def z₀ (s p : ℕ) := Root.point s (128*p)

def difference (s p : ℕ) := χ (1:Word s) - z₀ s p

def t (s p : ℕ) := ((2^p:ℕ):ℂ)^96 * difference s p

def b (a : Poly s) (d p : ℕ) :=
  defect (coeff a (dyadic s p) (centerBits s p) d 0 (2^s))

def U (a : Poly s) (d p j : ℕ) :=
  ((2^p:ℕ):ℂ)^32 / ((2^p:ℕ):ℂ)^(64*j) * b a d p j

theorem recenter (a : Poly s) (d p : ℕ) :
    1 - eval a d = Inverse.recentered (2^p) (2^s-1) (U a d p) (t s p) := by
  rw [centered a (dyadic s p) (centerBits s p),t]
  unfold value
  have he := Inverse.recenter (difference s p) (b a d p) (2^s-1)
    (show 0 < 2^p by positivity)
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at he
  exact he

theorem t_bound (hs : 2 ≤ s) (p : ℕ) : ‖t s p‖ ≤ 1 / 2^(32*p) := by
  unfold t difference
  rw [norm_mul,norm_pow,Complex.norm_natCast,norm_sub_rev]
  push_cast
  refine (mul_le_mul_of_nonneg_left (Root.accuracy hs (128*p)) (by positivity)).trans ?_
  rw [←pow_mul,mul_comm p 96,show 128*p = 96*p+32*p by omega,pow_add]
  exact le_of_eq (by field_simp)

variable {a : Poly s}

theorem b_zero (h : Ready p v a d) (hs : 2 ≤ s) :
    ‖b a d p 0‖ ≤ 2 * 2^(p+p) / 2^(128*p) := by
  have he : b a d p 0 = 1 - polyAt a d (z₀ s p) := by
    rw [b,defect,if_pos rfl,origin]
    rfl
  have hq : (2:ℝ)^s ≤ 2^p := pow_le_pow_right₀ (by norm_num) (by have := order h; omega)
  have he' := estimate a hs d (128*p)
  rw [evaluate_eq] at he'
  calc
    _ ≤ ‖1-eval a d‖ + ‖polyAt a d (z₀ s p)-eval a d‖ := by
      rw [he,norm_sub_rev (polyAt ..)]
      simpa only [dist_eq_norm] using dist_triangle (1:ℂ) (eval a d) (polyAt a d (z₀ s p))
    _ ≤ 1 / 2^(128*p) + (2:ℝ)^p * (2^p * (1/2^(128*p))) :=
      add_le_add h.close (he'.trans (mul_le_mul h.weight
        (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity) (by positivity)))
    _ = (1 + 2^(p+p)) / 2^(128*p) := by rw [pow_add _ p]; ring
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [show (1:ℝ) ≤ 2^(p+p) from one_le_pow₀ (by norm_num)]

theorem b_other (h : Ready p v a d) (j : ℕ) (hj : j ≠ 0) :
    ‖b a d p j‖ ≤ 2^(p+s*(j+1)) := by
  rw [b,defect,if_neg hj,zero_sub,norm_neg,pow_add _ p,pow_mul]
  have hz : ‖(dyadic s p).val (centerBits s p)‖ ≤ 1 := Root.contract _ _
  simpa using row_bound h hz 0 (2^s) j

end
end UnitaryQFT.Preprocessing.Calibration.Recenter
