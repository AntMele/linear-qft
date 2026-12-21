import UnitaryQFT.Classical.Table

/-! The table computation attains the requested accuracy after a fixed
number of updates. The bound below uses 32 instead of the sharper 9
from the paper, avoiding a separate invariant on the unit disk. -/
noncomputable section
namespace UnitaryQFT.Preprocessing.Table
open LinearQFT Finset
open scoped ComplexConjugate
variable {s : ℕ}

private theorem norm_avg (f : Word s → ℂ) (e : ℝ) (h : ∀ t, ‖f t‖ ≤ e) :
    ‖(∑ t, f t) / (2:ℂ)^s‖ ≤ e := by
  rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => e) (fun i _ => h i)).trans ?_)
  simp [Word, ZMod.card, mul_comm]

private theorem improve_bound {f : Data s} {e : ℝ} (he : e ≤ 1/3)
    (h : ∀ x y, ‖f x y - 1‖ ≤ e) (x y : Word s) :
    ‖improve f x y - 1‖ ≤ 32*e^2 := by
  let d t := f t y - 1
  let z := (∑ t, f (x+t) y * conj (f t y)) / (2:ℂ)^s
  have hp (t) : ‖d (x+t) * conj (d t)‖ ≤ e^2 := by
    rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (h (x+t) y) (h t y) (norm_nonneg _) ((norm_nonneg _).trans (h (x+t) y))
  have he0 := (norm_nonneg _).trans (h x y)
  have hz : ‖z-1‖ ≤ 3*e := by
    have hz' : z-1 = (∑ t, (d (x+t)*conj (d t) + d (x+t) + conj (d t))) / (2:ℂ)^s := by
      have hh (t) : d (x+t)*conj (d t) + d (x+t) + conj (d t) =
          f (x+t) y * conj (f t y) - 1 := by simp only [d,map_sub,map_one];ring
      simp only [hh,sum_sub_distrib,sub_div,z]
      simp [Word,ZMod.card]
    rw [hz']
    apply norm_avg
    intro t
    refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]
    have h₁ := (norm_add_le _ _).trans (add_le_add (hp t) (h (x+t) y))
    refine (add_le_add h₁ (h t y)).trans ?_
    nlinarith
  have hz2 : ‖z‖ ≤ 2 := by
    have ht := norm_sub_norm_le z 1
    rw [norm_one] at ht
    linarith
  have hd : ‖z-conj z‖ ≤ 2*e^2 := by
    let a t := d (x+t)*conj (d t)
    have ht (t) : a t - conj (a t) =
        (f (x+t) y * conj (f t y) - conj (f (x+t) y * conj (f t y))) +
        ((f t y - conj (f t y)) - (f (x+t) y - conj (f (x+t) y))) := by
      simp only [a,d,map_sub,map_mul,map_one,starRingEnd_self_apply]
      ring
    have hs : (∑ t, (f (x+t) y - conj (f (x+t) y))) =
        ∑ t, (f t y - conj (f t y)) :=
      Equiv.sum_comp (Equiv.addLeft x) (fun t => f t y - conj (f t y))
    have hh : z-conj z = (∑ t, (a t - conj (a t))) / (2:ℂ)^s := by
      simp only [ht,sum_add_distrib,sum_sub_distrib] at hs ⊢
      simp [z, map_sum, hs, map_ofNat, sub_div]
    rw [hh]
    apply norm_avg
    intro t
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hp t) (by rw [RCLike.norm_conj]; exact hp t))
  have hr : improve f x y - 1 =
      ((z-conj z) - 2*(z-1)*conj (z-1) - (z-1)^2*conj z) / 2 := by
    change z * (3-z*conj z) / 2 - 1 = _
    rw [map_sub,map_one]; ring
  rw [hr, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_ofNat]
  calc
    _ ≤ 2*e^2 + 2*(3*e)*(3*e) + (3*e)^2*2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg e]

theorem repeated_error (hs : 5 ≤ s) (f : Data s)
    (hf : ∀ x y, ‖f x y - 1‖ ≤ 1/(2:ℝ)^s) (j : ℕ) :
    ∀ x y, ‖(improve^[j] f) x y - 1‖ ≤ 1/(2:ℝ)^(5+(s-5)*2^j) := by
  induction j with
  | zero =>
    simpa [Nat.add_sub_of_le hs] using hf
  | succ j ih =>
    intro x y
    have he : 1/(2:ℝ)^(5+(s-5)*2^j) ≤ 1/3 := by
      exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (3:ℝ) ≤ 2^5).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))
    rw [Function.iterate_succ_apply']
    refine (improve_bound he ih x y).trans ?_
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
      show (32:ℝ) = 2^5 by norm_num, ←pow_add,one_mul,←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    rw [pow_succ (2:ℕ) j, ←mul_assoc]
    omega

/-- For fixed C and B ≤ a(p+1), one constant round count works for all
large widths. The update cost allows a degree-d polynomial number
of bit operations per table access and arithmetic operation. -/
theorem short_tables (C a d : ℕ) :
    ∃ j K : ℕ, ∀ p B : ℕ, 16*divisor C ≤ p+1 → B ≤ a*(p+1) →
      ∀ f : Data (subword C p), (∀ x y, ‖f x y - 1‖ ≤ 1/(2:ℝ)^subword C p) →
        (iterate (phased f) j).2 * (p+1)^d ≤ K*2^p ∧
        ∀ x y, ‖(iterate (phased f) j).1 x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*B) := by
  let j := Nat.clog 2 (64*a*divisor C)
  obtain ⟨K,hK⟩ := iterate_budget C d j
  refine ⟨j,K,fun p B hp hB f hf => ⟨hK p (by omega) _,?_⟩⟩
  have hh : 16 ≤ subword C p := by
    have h₀ : 16 ≤ (p+1)/divisor C := (Nat.le_div_iff_mul_le (divisor_pos _)).mpr hp
    have h₁ := Nat.le_log_of_pow_le (by decide : 1 < 2)
      (show 2^4 ≤ (p+1)/divisor C from h₀)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h₁
  have hr : 16*B ≤ (subword C p-5)*2^j := by
    have ht := (subword_bounds (by omega : 2*divisor C ≤ p+1)).2.2.le
    calc
      _ ≤ 16*(a*(2*divisor C*subword C p)) :=
        Nat.mul_le_mul_left _ (hB.trans (Nat.mul_le_mul_left _ ht))
      _ = subword C p*(32*a*divisor C) := by ring
      _ ≤ (2*(subword C p-5))*(32*a*divisor C) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = (subword C p-5)*(64*a*divisor C) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  intro x y
  rw [iterate_correct,phased, ←mul_sub_one, norm_mul, norm_χ, one_mul]
  exact (repeated_error (by omega) f hf j x y).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))

end UnitaryQFT.Preprocessing.Table
