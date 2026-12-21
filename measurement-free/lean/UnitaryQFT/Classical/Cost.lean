import UnitaryQFT.Bounds.Parameters
import Mathlib.Analysis.SpecificLimits.Normed

/-! Classical bit counts. All constants in the following estimates are
uniform in the register width and the requested precision. -/
namespace UnitaryQFT.Preprocessing
open Filter

def digits (n : ℕ) := Nat.clog 2 (2*n)
def quasi (d n : ℕ) := n * digits n ^ d

variable {u v n c d : ℕ}

theorem digits_pos (hn : 0 < n) : 1 ≤ digits n :=
  Nat.clog_pos (by decide : 1 < 2) (by omega)

theorem digits_le (n : ℕ) : digits n ≤ n := by
  by_cases hn : 0 < n
  · simpa [bits, digits] using (bit_range hn 0).2
  · simp [show n = 0 by omega, digits]

theorem exp_dyadic (hn : 0 < n) : 2^digits n ≤ 4*n := by
  have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < 2*n)
  change 2^(digits n).pred < 2*n at hh
  rw [← Nat.succ_pred_eq_of_pos (digits_pos hn), pow_succ]
  omega

theorem poly_exp (d : ℕ) : ∃ A : ℕ, ∀ t : ℕ, t^d ≤ A*2^t := by
  have he := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d
    (by norm_num : (1:ℝ) < 2)).bound (by norm_num : (0:ℝ) < 1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N^d+1, fun t => ?_⟩
  rcases le_total N t with h|h
  · have hh := hN t h
    simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^d),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^t),one_mul] at hh
    exact (by exact_mod_cast hh : t^d ≤ 2^t).trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact (Nat.pow_le_pow_left h d).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem poly_digits (d : ℕ) : ∃ A : ℕ, ∀ n : ℕ, 0 < n → digits n ^ d ≤ A*n := by
  obtain ⟨A,hA⟩ := poly_exp d
  refine ⟨A*4,fun n hn => ?_⟩
  rw [mul_assoc]
  exact (hA _).trans (Nat.mul_le_mul_left A (exp_dyadic hn))

def stretch (d c : ℕ) := c*(c+1)^d

theorem digits_scale (hv : 0 < v) (hu : u ≤ c*v) : digits u ≤ (c+1)*digits v := by
  have h : digits u ≤ c + digits v := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    calc
      _ ≤ 2*(c*v) := Nat.mul_le_mul_left _ hu
      _ = c*(2*v) := by ring
      _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.le_pow_clog (by decide) _)
  rw [add_mul, one_mul]
  exact h.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right c (digits_pos hv)) _)

theorem quasi_scale (d : ℕ) (hv : 0 < v) (hu : u ≤ c*v) :
    quasi d u ≤ stretch d c * quasi d v := by
  refine (Nat.mul_le_mul hu (Nat.pow_le_pow_left (digits_scale hv hu) d)).trans_eq ?_
  rw [mul_pow, stretch, quasi]
  ring

theorem quasi_split (d : ℕ) (hu : 0 < u) (hv : 0 < v) (hn : n ≤ c*(u+v)) :
    quasi d n ≤ stretch d (2*c) * (quasi d u + quasi d v) := by
  rcases le_total u v with h | h
  · have hn' : n ≤ 2*c*v := hn.trans
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_right h v)).trans_eq (by ring))
    exact (quasi_scale d hv hn').trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · have hn' : n ≤ 2*c*u := hn.trans
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_left h u)).trans_eq (by ring))
    exact (quasi_scale d hu hn').trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem quasi_raise (hd : 1 ≤ d) (hn : 0 < n) :
    n*digits n ≤ quasi d n := by
  simpa [quasi] using Nat.mul_le_mul_left n (Nat.pow_le_pow_right (digits_pos hn) hd)

end UnitaryQFT.Preprocessing
