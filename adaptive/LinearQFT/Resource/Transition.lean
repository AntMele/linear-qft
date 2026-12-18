import LinearQFT.Resource.Translation

/-! The single-copy bound of Lemma IV.2, including bit zero. -/

noncomputable section
namespace LinearQFT

open Finset
open scoped Real ComplexConjugate

variable {p : ℕ}

def previous (x : Word p) : ℕ → Bool
  | 0 => false
  | k+1 => bit x k

def transition (x : Word p) (k : ℕ) := bit x k ^^ previous x k

@[simp] theorem transition_zero (x : Word p) : transition x 0 = bit x 0 := by
  simp [transition, previous]

theorem transition_recover (x : Word p) (k : ℕ) :
    transition x k ^^ previous x k = bit x k := by
  unfold transition
  cases bit x k <;> cases previous x k <;> rfl

theorem transition_interval (x : Word p) (k : ℕ) (h : transition x k = true) :
    2^(k+1) ≤ 4 * (x.val % 2^(k+1)) ∧
    4 * (x.val % 2^(k+1)) < 3 * 2^(k+1) := by
  cases k with
  | zero =>
    simp [bit, Nat.testBit_zero] at h
    norm_num [h]
  | succ k =>
    rw [mod_digit, mod_digit, digit_if, digit_if, pow_succ _ (k+1), pow_succ _ k]
    have hr := Nat.mod_lt x.val (by positivity : 0 < 2^k)
    simp only [transition, previous, bit] at h
    cases h₁ : x.val.testBit (k+1) <;> cases h₂ : x.val.testBit k <;>
      simp [h₁, h₂] at h ⊢ <;> omega

theorem transition_cos (x : Word p) (k : ℕ) (h : transition x k = true) :
    Real.cos (2 * π * (↑(x.val % 2^(k+1)) / (2:ℝ)^(k+1))) ≤ 0 := by
  have H := transition_interval x k h
  have hl : (2:ℝ)^(k+1) ≤ 4 * (↑(x.val % 2^(k+1)) : ℝ) := by exact_mod_cast H.1
  have hu : 4 * (↑(x.val % 2^(k+1)) : ℝ) < 3 * (2:ℝ)^(k+1) := by exact_mod_cast H.2
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hl Real.pi_pos.le]
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu.le Real.pi_pos.le]

theorem transition_separation (x : Word p) {k : ℕ} (hk : k < p)
    (h : transition x k = true) : 2 ≤ ‖χ (x * 2^(p-(k+1))) - 1‖^2 := by
  rw [χ_high_bit _ _ hk, turn, phase_sub_sq]
  linarith [transition_cos x k h]

namespace Resource

inductive Side | u | v deriving DecidableEq, Fintype

def Side.get (s : Side) (l : Label p) : Word p :=
  match s with
  | .u => l.1
  | .v => l.2

def Side.offset (s : Side) (p k : ℕ) : Pair p :=
  match s with
  | .u => (0,2^(p-(k+1)))
  | .v => (2^(p-(k+1)),0)

theorem Side.separated (s : Side) (l : Label p) {k : ℕ} (hk : k < p)
    (h : transition (s.get l) k = true) : 2 ≤ ‖osc l (s.offset p k) - 1‖^2 := by
  have he := transition_separation _ hk h
  cases s with
  | u => simpa [osc, offset, get] using he
  | v =>
    simp only [osc, offset, mul_zero, zero_sub, χ_neg]
    have hc (z : ℂ) : ‖conj z - 1‖ = ‖z - 1‖ := by
      simpa only [map_sub, map_one] using Complex.norm_conj (z-1)
    rw [hc]
    exact he

theorem Side.energy (s : Side) (p w k : ℕ) :
    (∑ l, weights (raw p w) l * ‖osc l (s.offset p k) - 1‖^2) ≤ 2 * alpha w := by
  cases s
  · exact energy_second p w _
  · exact energy_first p w _

theorem transition_bound (p w : ℕ) (s : Side) {k : ℕ} (hk : k < p) :
    (∑ l, if transition (s.get l) k then weights (raw p w) l else 0) ≤ alpha w := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum ?_) (s.energy p w k)
  intro l _
  have hn := weight_nonneg (raw p w) l
  by_cases h : transition (s.get l) k = true
  · rw [if_pos h, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (s.separated l hk h) hn
  · rw [if_neg h, mul_zero]
    exact mul_nonneg hn (sq_nonneg _)

end Resource
end LinearQFT
