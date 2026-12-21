import UnitaryQFT.Inverse.Kernel

/-!
Appendix M. We bound the two majorants used to discard long terms.
The comparison-series majorant counts all pairs of series lengths.
The polynomial majorant counts both omitted factors and omitted digits.
-/

noncomputable section
namespace UnitaryQFT.Inverse
open Finset

variable {n k p P K : ℕ} {a s : ℝ}

/-- The number of ways to distribute n-k places among the 2k lengths. -/
theorem lengths_bound (h : k ≤ n) : (n+k-1).choose (2*k-1) ≤ 4 ^ n := by
  calc
    _ ≤ 2 ^ (n+k-1) := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ (2*n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul]; rfl

/-- Here a bounds the total weight of the groups per factor and
s bounds the ratio of each short geometric series. -/
def lossMajorant (a s : ℝ) (n : ℕ) :=
  ∑ k ∈ Icc 1 n, ((n+k-1).choose (2*k-1) : ℝ) * a ^ k * s ^ (n-k)

theorem lossMajorant_bound (ha : 0 ≤ a) (hs : a ≤ s) (n : ℕ) :
    lossMajorant a s n ≤ (8 * s) ^ n := by
  have hs' := ha.trans hs
  calc
    _ ≤ ∑ _ ∈ Icc 1 n, (4 : ℝ)^n * s^n := by
      refine sum_le_sum ?_
      intro k hk
      have hk' : k ≤ n := (mem_Icc.mp hk).2
      have hc : ((n+k-1).choose (2*k-1) : ℝ) ≤ 4 ^ n := by exact_mod_cast lengths_bound hk'
      rw [mul_assoc]
      refine mul_le_mul hc ?_ (by positivity) (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hs _) (pow_nonneg hs' _)) ?_
      rw [← pow_add, Nat.add_sub_of_le hk']
    _ = (n : ℝ) * (4 ^ n * s ^ n) := by simp
    _ ≤ (2 : ℝ)^n * (4 ^ n * s ^ n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ = _ := by rw [← mul_pow, ← mul_pow]; ring

/-- A common cutoff K suffices when pK ≥ P. -/
theorem geometric_cutoff {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (bound : ∀ j, f j ≤ ((1 : ℝ) / 2 ^ p) ^ j) (hp : 0 < p) (hK : P ≤ p*K) :
    Summable (fun j => f (j+(K+1))) ∧
      (∑' j, f (j+(K+1))) ≤ 1 / 2 ^ P := by
  let r := (1 : ℝ) / 2 ^ p
  have hr : r ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ≤ 2 ^ p := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hp
    unfold r
    gcongr
  have hr' : 0 ≤ r := by unfold r; positivity
  have hg := (hasSum_geometric_of_lt_one hr' (by linarith)).mul_right (r ^ (K+1))
  have maj (j : ℕ) : f (j+(K+1)) ≤ r ^ j * r ^ (K+1) := by
    rw [← pow_add]
    exact bound _
  have hs := Summable.of_nonneg_of_le (fun j => hf _) maj hg.summable
  refine ⟨hs, (hs.tsum_le_tsum maj hg.summable).trans ?_⟩
  rw [hg.tsum_eq]
  calc
    _ ≤ 2 * r ^ (K+1) := by
      exact mul_le_mul_of_nonneg_right
        ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) (by positivity)
    _ ≤ _ := by
      unfold r
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, ← pow_mul,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        show (2 : ℝ) * 2 ^ P = 2 ^ (P+1) by rw [pow_succ']]
      apply pow_le_pow_right₀ (by norm_num)
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- The loss series tail after the comparison tests, with P = 2^p. -/
theorem loss_cutoff (hp : 0 < p) (hP : P = 2 ^ p) (large : 8 ≤ P) (hK : P ≤ p*K)
    (ha : 0 ≤ a) (small : a ≤ 1 / (P : ℝ)^2) :
    (∑' j, lossMajorant a (1 / (P : ℝ)^2) (j+(K+1))) ≤ 1 / 2 ^ P := by
  have hP' : (P : ℝ) = 2 ^ p := by exact_mod_cast hP
  have h8 : (8 : ℝ) ≤ P := by exact_mod_cast large
  have h0 : (0 : ℝ) < P := by linarith
  have h : 8 * (1 / (P : ℝ)^2) ≤ 1 / (2 : ℝ)^p := by
    rw [← hP', ← mul_div_assoc, div_le_div_iff₀ (by positivity) h0]
    nlinarith
  refine (geometric_cutoff ?_ ?_ hp hK).2
  · intro j
    exact sum_nonneg fun _ _ => by positivity
  · intro j
    exact (lossMajorant_bound ha small j).trans (pow_le_pow_left₀ (by positivity) h j)

/-- Number of bits still available for the prefix comparison after selecting
the indices, degrees, digit positions and components. -/
theorem polynomial_prefix {h : ℕ} (hk : k ≤ n) (hn : n ≤ K) (hh : n ≤ h) (hh' : h ≤ P) :
    let w := p + 2*p*k + (p+1)*n
    let b := 32*p*n + h
    (0 < n → 28*p*n ≤ b-w) ∧ b-w ≤ 32*p*K + P := by
  have hp := Nat.mul_le_mul_left (2*p) hk
  have hK := Nat.mul_le_mul_left (32*p) hn
  constructor
  · intro hn'
    have hpos := Nat.mul_le_mul_left p hn'
    simp only [Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at *
    omega
  · omega

/-- The two polynomial truncation terms sum to at most twice 2⁻ᴾ. -/
theorem polynomial_cutoff (hp : 0 < p) (hP : P = 2 ^ p) (large : 2 ≤ P) (hK : P ≤ p*K) :
    (∑' j, (4 / (P : ℝ)^31) ^ (j+(K+1))) +
      (1 / (2 : ℝ)^P) * (∑' j : ℕ, (4 / (P : ℝ)^30) ^ (j+1)) ≤ 2 / 2 ^ P := by
  have hp' : (P : ℝ) = 2 ^ p := by exact_mod_cast hP
  have h2 : (2 : ℝ) ≤ P := by exact_mod_cast large
  have h0 : (0 : ℝ) < P := by linarith
  have h31 : 4 / (P : ℝ)^31 ≤ 1 / 2 ^ p := by
    rw [← hp', div_le_div_iff₀ (by positivity) h0, one_mul, show 31 = 30+1 by rfl, pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ h0.le
    exact le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 30) (pow_le_pow_left₀ (by norm_num) h2 _)
  have h30 : 4 / (P : ℝ)^30 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact le_trans (by norm_num : (4 : ℝ)*2 ≤ 2 ^ 30) (pow_le_pow_left₀ (by norm_num) h2 _)
  have htail := (geometric_cutoff (f := fun j => (4 / (P : ℝ)^31) ^ j)
    (fun j => by positivity) (fun j => pow_le_pow_left₀ (by positivity) h31 _) hp hK).2
  have hdigit := (geometric_cutoff (f := fun j => (4 / (P : ℝ)^30) ^ j) (p := 1) (P := 0)
    (K := 0) (fun j => by positivity) (fun j => pow_le_pow_left₀ (by positivity)
    (by simpa using h30) _) (by decide) (by decide)).2
  simp only [zero_add, pow_zero, div_one] at hdigit
  rw [show (2 : ℝ) / 2 ^ P = 1 / 2 ^ P + 1 / 2 ^ P by ring]
  exact add_le_add htail (mul_le_of_le_one_right (by positivity) hdigit)

/-- The rescaling used for the dyadic expansion does not change any polynomial term. -/
theorem recenter_term (x b : ℂ) {u : ℂ} (hu : u ≠ 0) (j : ℕ) :
    b * x ^ j = (1 / u ^ (32*(1+j))) * (u^32 / u^(64*j) * b) * (u^96 * x)^j := by
  rw [mul_pow, ← pow_mul, show 32*(1+j) = 32 + 32*j by ring, pow_add,
    show 96*j = 32*j + 64*j by ring, pow_add]
  field_simp

def recentered (P d : ℕ) (u : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑ j ∈ range (d+1), (1 / (P : ℂ) ^ (32*(1+j))) * u j * t ^ j

/-- Only the centered variable needs high precision. -/
theorem recenter (x : ℂ) (b : ℕ → ℂ) (d : ℕ) (hP : 0 < P) :
    (∑ j ∈ range (d+1), b j * x ^ j) =
      recentered P d (fun j => (P : ℂ)^32 / (P : ℂ)^(64*j) * b j) ((P : ℂ)^96 * x) :=
  sum_congr rfl fun j _ => recenter_term x (b j) (by exact_mod_cast hP.ne') j

theorem unit_power_difference {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (j : ℕ) :
    ‖x ^ j - y ^ j‖ ≤ j * ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ ∑ _ ∈ range j, (1 : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i _
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (by positivity) (pow_le_one₀ (norm_nonneg _) hy)
    _ = _ := by simp

/-- Propagation of the error in t through the recentered series. -/
theorem recentered_rounding {x y : ℂ} {d : ℕ} (u : ℕ → ℂ)
    (hu : ∀ j ≤ d, ‖u j‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (P : ℕ) :
    ‖recentered P d u x - recentered P d u y‖ ≤
      ‖x - y‖ * ∑ j ∈ range (d+1), (j : ℝ) / (P : ℝ) ^ (32*(1+j)) := by
  rw [recentered, recentered, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j hj
  rw [mem_range] at hj
  rw [← mul_sub, norm_mul, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (1 / (P : ℝ) ^ (32*(1+j))) * 1 * (j * ‖x-y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hu j (by omega)) (by positivity))
        (unit_power_difference hx hy j) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end UnitaryQFT.Inverse
