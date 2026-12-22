import UnitaryQFT.Grouped.Scalar

/-! Expanding the product of the scalar Taylor polynomials gives one term for each vector of multiplicities. Only this analysis uses a sum over all such vectors. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Grouped

open Multiplicity
variable {p g k m K j : ℕ}

noncomputable section


def inverses (x : ListOf g p) := ∏ i, 1 / (↑(values x i).factorial : ℂ)
def term (z : Fin g → ℂ) (x : ListOf g p) := weight z x * (angle^degree x * inverses x)

theorem term_le (z : Fin g → ℂ) (x : ListOf g p) :
    ‖term z x‖ ≤ ‖weight z x‖ := by
  rw [term,norm_mul,norm_mul,norm_pow,inverses,norm_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply mul_le_one₀ (pow_le_one₀ (norm_nonneg _) angle_le) (by positivity)
  refine prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [norm_div,norm_one,Complex.norm_natCast]
  exact one_div_le_one_div_of_le (by norm_num) (Nat.one_le_cast.mpr (Nat.factorial_pos _)) |>.trans
    (by norm_num)

theorem expansion (p : ℕ) (z : Fin g → ℂ) :
    (∑ x : ListOf g p, term z x) = ∏ i, poly p (angle*z i) := by
  have he (i : Fin g) : poly p (angle*z i) =
      ∑ j : Word p, (angle*z i)^j.val / (↑j.val.factorial:ℂ) :=
    (Series.Parts.word_sum (fun j => (angle*z i)^j / (↑j.factorial:ℂ))).symm
  simp_rw [he]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [term,weight,degree,inverses,values,mul_pow,div_eq_mul_inv,one_mul,
    prod_mul_distrib,prod_pow_eq_pow_sum]
  ring

theorem product_error {u v : Fin g → ℂ} {a d : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ d)
    (hu : ∀ i, ‖u i‖ ≤ a) (hv : ∀ i, ‖v i‖ ≤ a) (he : ∀ i, ‖u i - v i‖ ≤ d)
    (s : Finset (Fin g)) :
    ‖(∏ i ∈ s, u i) - ∏ i ∈ s, v i‖ ≤ (s.card:ℝ)*d*a^s.card := by
  have ha' : 0 ≤ a := by linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ,pow_succ]
    have hv' : ‖∏ j ∈ s, v j‖ ≤ a^s.card := by
      rw [norm_prod,←prod_const]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hv j)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u i * ∏ j ∈ s, v j) _).trans ?_
    rw [←mul_sub,←sub_mul,norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hu i) ih (norm_nonneg _) ha')
      (mul_le_mul (he i) hv' (norm_nonneg _) hd)).trans ?_
    linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ d*a^s.card)]

theorem expanded (hp : 2 ≤ p) (hg : g ≤ 2^p) {z : Fin g → ℂ} (h : Small p z) :
    ‖(∑ x : ListOf g p, term z x) - Complex.exp (∑ i, angle*z i)‖ ≤
      (2^p:ℝ)*(2/2^(64*2^p))*2 := by
  rw [expansion,Complex.exp_sum]
  have ha : 1 ≤ 1 + extra p := le_add_of_nonneg_right (by unfold extra;positivity)
  have he := product_error ha (by positivity : 0 ≤ (2:ℝ)/2^(64*2^p))
    (fun i => poly_le hp (scaled_le h i)) (fun i => exp_le hp (scaled_le h i))
    (scalar_error hp h) univ
  rw [card_univ,Fintype.card_fin] at he
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity))
    (room hp hg) (by positivity) (by positivity))

end

end Grouped

end UnitaryQFT.Preprocessing.Wired
