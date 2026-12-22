import HexagonV2.Factorial.Cut
import UnitaryQFT.Grouped.Error

/-!
# The grouped expansion with two cutoffs

We keep at most P/p + 1 ordinary factors and five times as many
extra comparisons, where P = 2^p. We charge the error of approximating
all reciprocal factorials once per multiplicity vector.
-/

noncomputable section
namespace HexagonV2.Expansion
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT.Preprocessing.Wired
open UnitaryQFT.Preprocessing.Wired.Multiplicity UnitaryQFT.Preprocessing.Wired.Select
open HexagonV2.Factorial
open scoped Classical

variable {p g L n q j m a b k t u v H : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def extra (p : ℕ) := 5 * slots p

theorem extra_le (hp : 16 ≤ p) : extra p ≤ 2^p := by
  have ht := Nat.lt_two_pow_self (n:=p)
  have he := Nat.mul_le_mul_right (2^p / p) hp
  have hh := Nat.mul_div_le (2^p) p
  unfold extra slots
  omega

theorem extra_cut (hp : 16 ≤ p) : 9*2^p ≤ 2*p*extra p := by
  have ht : 2^p ≤ p*slots p := by
    unfold slots
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (2^p) p
    have := Nat.mod_lt (2^p) (by omega : 0 < p)
    omega
  unfold extra
  ring_nf at ht ⊢; omega

def sample (x : ListOf g p) :=
  (∏ i, keys p (values x i)) * ∑ J : ListOf g p,
    if degree J < extra p then ∏ i, series p (values x i) (values J i) else 0

def contribution (z : Fin g → ℂ) (x : ListOf g p) :=
  if eligible (slots p) x then
    Grouped.weight z x * (Grouped.scale p ^ degree x * sample x) else 0

/-- Only the linear-size lists enter the coefficient approximation. -/
theorem pointwise (hp : 16 ≤ p) (x : ListOf g p) (hx : degree x ≤ slots p) :
    ‖Grouped.scale p ^ degree x * sample x - Grouped.angle ^ degree x * Grouped.inverses x‖ ≤
      (2^p:ℝ)*(2/2^Quotients.limit p) + 1/2^(8*2^p) := by
  have hh := Quotients.power_gap (Grouped.scale_le p) Grouped.angle_le (Grouped.scale_err p) (degree x)
  have hd : (degree x:ℝ) ≤ 2^p := by
    exact_mod_cast hx.trans (Sampling.budget (by omega : 2 ≤ p)).limit
  apply Inner.close_prod (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (Grouped.scale_le _))
    (Grouped.inverse_le x) (hh.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
  exact Factorial.error (values x) (by omega)
    (hx.trans (Sampling.budget (by omega : 2 ≤ p)).limit) (extra_le hp) (extra_cut hp)

theorem weight_error (hp : 16 ≤ p) (hg : g ≤ 2^p) {z : Fin g → ℂ}
    (h : Grouped.Small p z) :
    ‖(∑ x : ListOf g p, contribution z x) - ∑ x : ListOf g p, Grouped.selected z x‖ ≤
      2*((2^p:ℝ)*(2/2^Quotients.limit p)+1/2^(8*2^p)) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Grouped.total (by omega) hg h) (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [contribution,Grouped.selected,Grouped.term]
  split
  · next hx =>
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (pointwise hp _ (of_decide_eq_true hx).2) (norm_nonneg _)
  · rw [sub_self,norm_zero]; positivity

theorem precision (p : ℕ) :
    2*((2^p:ℝ)*(2/2^Quotients.limit p)+1/2^(8*2^p)) +
      (2/2^(64*2^p)+(2^p:ℝ)*(2/2^(64*2^p))*2) ≤ 1/2^(6*2^p) := by
  have he : (1:ℝ)/2^(16*2^p) ≤ 1/2^(8*2^p) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hh : (4:ℝ)/2^(8*2^p) ≤ 1/2^(6*2^p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by have := Nat.two_pow_pos p; omega)
  have hc : (2^p:ℝ)*(2/2^Quotients.limit p) ≤ 2^p*(3/2^Quotients.limit p) := by
    gcongr; norm_num
  have hh' := (Grouped.precision p).trans he
  refine le_trans (b:=(1:ℝ)/2^(8*2^p)+2*(1/2^(8*2^p))) ?_ ?_
  · linarith only [hc,hh']
  · apply le_trans _ hh
    field_simp
    norm_num

theorem approximates (hp : 16 ≤ p) (hg : g ≤ 2^p) {z : Fin g → ℂ}
    (h : Grouped.Small p z) :
    ‖(∑ x : ListOf g p, contribution z x) -
      (Complex.exp (∑ i, Grouped.angle*z i)-1)‖ ≤ 1/(2:ℝ)^(6*2^p) := by
  rw [sub_sub_eq_add_sub,add_comm _ (1:ℂ)]
  have he := weight_error hp hg h
  rw [← add_sub_add_left_eq_sub _ _ (1:ℂ)] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
    he ?_).trans (precision p))
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (Grouped.cut_error (by omega) hg h) (Grouped.expanded (by omega) hg h))

end HexagonV2.Expansion
