import UnitaryQFT.Calibration.Root
import UnitaryQFT.Calibration.Grid

/-! A uniform precision bound for the powers of two used in both
the short simulation and the high-precision recentering. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate

variable {s n d m k : ℕ}
namespace Root

def bits (s t : ℕ) := 2*t+s+2

def approximate (s t : ℕ) : Gaussian :=
  let D := 2^bits s t
  ⟨cosine D (s-2),sine D (s-2)⟩

noncomputable def point (s t : ℕ) := (approximate s t).val (bits s t+1)

theorem contract (s t : ℕ) : ‖point s t‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [point,Gaussian.val_sq,one_pow,div_le_iff₀ (by positivity),one_mul,pow_succ' (2:ℝ)]
  simp only [approximate,Gaussian.normSq,Int.cast_add,←sq]
  exact_mod_cast disk (2^bits s t) (s-2)

theorem numerical {u v X Y D e : ℝ} (hd : 1 ≤ D)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ Y) (hx : u ≤ X) (h : X ≤ u+e)
    (_he : 0 ≤ e) (hxy : X^2 + Y^2 = (2*D)^2)
    (hm : (2*D)^2 - (4*D+1) ≤ u^2+v^2) (hp : u^2+v^2 ≤ (2*D)^2) :
    (u-X)^2 + (v-Y)^2 ≤ (8*e+5)*D := by
  have ha : X ≤ 2*D := by nlinarith [sq_nonneg Y]
  have hb : X^2-u^2 ≤ 4*D*e := by
    nlinarith [mul_le_mul_of_nonneg_right (show X+u ≤ 4*D by linarith)
      (sub_nonneg.mpr hx),mul_le_mul_of_nonneg_left h (show 0 ≤ 4*D by linarith)]
  have hc : (u-X)^2 ≤ X^2-u^2 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hx)]
  rcases le_total v Y with hh|hh
  · have : (v-Y)^2 ≤ Y^2-v^2 := by nlinarith [mul_nonneg hv (sub_nonneg.mpr hh)]
    nlinarith
  · have : (v-Y)^2 ≤ v^2-Y^2 := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hh)]
    nlinarith

theorem phase_eq (n : ℕ) : χ (1 : Word (n+2)) = phase (Rad.angle n) := by
  rw [←Nat.cast_one,χ_nat,turn,Rad.angle]
  push_cast
  rw [pow_succ 2 (n+1)]
  congr 1
  ring

theorem estimate (D n : ℕ) (hD : 1 ≤ D) :
    ((cosine D n:ℝ) - 2*D*Real.cos (Rad.angle n))^2 +
      ((sine D n:ℝ) - 2*D*Real.sin (Rad.angle n))^2 ≤ (8*n+5)*D := by
  obtain ⟨hx,hy⟩ := cosine_accuracy D n
  rw [Rad.root_cos] at hx hy
  have hs : 0 ≤ Real.sin (Rad.angle n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by unfold Rad.angle; positivity)
      ((Rad.angle_le n).trans (by linarith [Real.pi_pos]))
  refine numerical (by exact_mod_cast hD) (by positivity) (by positivity) (by positivity)
    (by linarith) (by linarith) (by positivity) ?_ (square_loss D n) ?_
  · linear_combination (2*(D:ℝ))^2 * Real.sin_sq_add_cos_sq (Rad.angle n)
  · exact_mod_cast disk D n

theorem budget (n t : ℕ) :
    (8*(n:ℝ)+5) * 2^bits (n+2) t * ((2:ℝ)^t)^2 ≤ (2*2^bits (n+2) t)^2 := by
  have hn : (8*(n:ℝ)+5) ≤ 4*2^(n+2+2) := by
    have hh : (n:ℝ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
    rw [pow_add,pow_add]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity))
    (by positivity)).trans_eq ?_
  simp only [bits,pow_add,mul_comm 2 t,pow_mul]
  ring

theorem accuracy {s : ℕ} (hs : 2 ≤ s) (t : ℕ) :
    ‖point s t - χ (1 : Word s)‖ ≤ 1/(2:ℝ)^t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hs
  let D := 2^bits (n+2) t
  have hd : (D:ℝ) = 2^bits (n+2) t := by unfold D; push_cast; rfl
  have hh := estimate D n (Nat.one_le_pow _ _ (by decide))
  rw [hd] at hh
  have hu := (mul_le_mul_of_nonneg_right hh
    (sq_nonneg ((2:ℝ)^t))).trans (budget n t)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq,phase_eq,phase]
  simp only [point,Gaussian.val_re,Gaussian.val_im,Complex.sub_re,Complex.sub_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,approximate,
    Nat.add_sub_cancel,Int.cast_natCast,pow_succ' (2:ℝ) (bits _ _)]
  rw [div_sub' (by positivity),div_sub' (by positivity),div_pow,div_pow,
    ←add_div,div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_pow,one_mul]
  exact hu

end Root
end UnitaryQFT.Preprocessing.Calibration
