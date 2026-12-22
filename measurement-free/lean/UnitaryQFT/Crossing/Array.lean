import UnitaryQFT.Crossing.Limit

/-! The error bound for discarding long products is pointwise after the averages over the two shortened kernels. We include the cost of the ordered index in each factor. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


abbrev Rows (k p q : ℕ) := Fin k → Draw p q
def cells (x : Draw p q) := 1 + x.2.1.val + x.2.2.val
def work (z : Rows k p q) := ∑ i, cells (z i)
def bitsPaid (p q : ℕ) := amount p q - p

noncomputable section

def row (x : Draw p q) := base x/2^bitsPaid p q
def batch (z : Rows k p q) := ∏ i, row (z i)
def kept (K : ℕ) (z : Rows k p q) := if work z ≤ K then batch z else 0
def wanted (p q : ℕ) : ℂ := 2^p * loss q

variable (h : Ready p q)
include h

theorem credit : p+6 ≤ bitsPaid p q := by
  have := h.pay
  unfold bitsPaid;omega

theorem base_bound (x : Draw p q) :
    ‖row x‖ ≤ 1 / 2^(p*cells x) := by
  have ht := (rate_bound h.even x.1).trans
    (show 1/((2:ℝ)^p)^2 ≤ 1/2^p from ?_)
  rw [row,base,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,Complex.norm_conj,
    Complex.norm_ofNat]
  calc
    _ ≤ 1 * ((1/(2:ℝ)^p)^x.2.1.val * (1/2^p)^x.2.2.val) / 2^p := by
      have hh : p ≤ bitsPaid p q := by have := credit h;omega
      gcongr
      · exact mass_bound _
      · norm_num
    _ = _ := by
      rw [one_mul,div_pow,div_pow,one_pow,one_pow,←pow_mul,←pow_mul,
        div_mul_div_comm,one_mul,div_div,←pow_add,←pow_add]
      exact congrArg (fun n : ℕ => 1/(2:ℝ)^n) (by unfold cells;ring)
  all_goals
    exact one_div_le_one_div_of_le (by positivity)
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))

theorem row_le (x : Draw p q) : ‖row x‖ ≤ 1 :=
  (base_bound h x).trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))

theorem wanted_le : ‖wanted p q‖ ≤ 1 := by
  rw [wanted,norm_mul,norm_pow,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (loss_tiny h) (by positivity)).trans ?_
  rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem row_error : ‖avg (row (p:=p) (q:=q)) - wanted p q‖ ≤ 1/2^(2^p) := by
  have he (x : Draw p q) : row x = 2^p * scaled x := by
    rw [row,scaled,show amount p q = bitsPaid p q + p by
      have := h.pay;unfold bitsPaid;omega,pow_add]
    field_simp
  rw [show row (p:=p) (q:=q) = fun x => 2^p * scaled x from funext he,avg_mul,wanted]
  exact estimate h

theorem batch_small (hK : 2^p ≤ p*K) (x : Rows k p q) :
    ‖kept K x - batch x‖ ≤ 1 / 2^(2^p) := by
  by_cases hu : work x ≤ K
  · rw [kept,if_pos hu,sub_self,norm_zero];positivity
  rw [kept,if_neg hu,zero_sub,norm_neg,batch,norm_prod]
  refine (prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => base_bound h (x i))).trans ?_
  rw [prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum,←mul_sum]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (hK.trans (Nat.mul_le_mul_left _ (not_le.mp hu).le)))

end

end Crossing

end UnitaryQFT.Preprocessing.Wired
