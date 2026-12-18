import LinearQFT.Expanders.Walk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-! The binomial estimates for the constant-size local graph. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

namespace Local

/-- The constants here are chosen for a short counting proof. -/
def factor : ℝ := 3 * 3^30 * (30*4096)^32
def radius : ℝ := 1/(4*factor)

theorem radius_pos : 0 < radius := by unfold radius factor; positivity

theorem radius_small : radius ≤ 1/4096 := by norm_num [radius,factor]

theorem binomial {m k : ℕ} (hm : 0 < m) :
    (m.choose k:ℝ) * ((k:ℝ)/m)^k ≤ 3^k := by
  calc
    _ ≤ ((m:ℝ)^k / k.factorial) * ((k:ℝ)/m)^k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ = (k:ℝ)^k/k.factorial := by
      rw [div_pow]; field_simp
    _ ≤ Real.exp k := Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _

theorem one_level {D B s : ℕ} (hb : 0 < B) (hd : D = 4096*B)
    (hs : (s:ℝ) ≤ radius * D) :
    (D.choose s:ℝ) * ((32*B : ℕ).choose (30*s):ℝ) * ((30:ℝ)*s/B)^(32*s) ≤ (1/4:ℝ)^s := by
  have hn : 0 < D := by omega
  let z := (s:ℝ) / D
  have hz : 0 ≤ z := by unfold z; positivity
  have he : 30*(s:ℝ)/B = (30*4096)*z := by
    unfold z; rw [hd]; push_cast; field_simp
  have h₁ : (D.choose s:ℝ) * z^s ≤ 3^s := binomial hn
  have h₂ : ((32*B : ℕ).choose (30*s):ℝ) * z^(30*s) ≤ 3^(30*s) := by
    have hc : ((32*B : ℕ).choose (30*s):ℝ) ≤ (D.choose (30*s) : ℝ) :=
      by exact_mod_cast Nat.choose_le_choose (30*s) (show 32*B ≤ D by omega)
    have hz' : z ≤ ((30*s:ℕ):ℝ)/D := by
      unfold z
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show s ≤ 30*s by omega)) (by positivity)
    exact (mul_le_mul hc (pow_le_pow_left₀ hz hz' _) (by positivity) (by positivity)).trans
      (binomial hn)
  have hc : factor * z ≤ 1/4 := by
    have hpos : 0 < factor := by unfold factor; positivity
    have hle : z ≤ radius := (div_le_iff₀ (by positivity)).mpr hs
    refine (mul_le_mul_of_nonneg_left hle hpos.le).trans ?_
    unfold radius
    exact le_of_eq (by field_simp)
  rw [he,mul_pow,show 32*s = s + (30*s) + s by omega,
    pow_add z,pow_add z]
  calc
    _ = ((D.choose s:ℝ) * z^s) * (((32*B : ℕ).choose (30*s):ℝ) * z^(30*s)) *
        (((30:ℝ)*4096)^(s+30*s+s) * z^s) := by ring
    _ ≤ 3^s * 3^(30*s) * (((30:ℝ)*4096)^(s+30*s+s) * z^s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity)
    _ = (factor*z)^s := by
      rw [show s + 30*s+s = 32*s by omega,factor,mul_pow _ z,mul_pow (_*_) ((30*4096:ℝ)^32),
        mul_pow 3 ((3:ℝ)^30),pow_mul 3,pow_mul ((30:ℝ)*4096),mul_assoc _ _ (z^s)]
    _ ≤ _ := pow_le_pow_left₀ (by unfold factor; positivity) hc _

theorem series (D : ℕ) : ∑ i ∈ range D, (1/4:ℝ)^(i+1) < 1 := by
  simp only [pow_succ,← sum_mul]
  linarith [geom_sum_mul (1/4:ℝ) D,show 0 ≤ (1/4:ℝ)^D by positivity]

end Local

end LinearQFT.Expanders
