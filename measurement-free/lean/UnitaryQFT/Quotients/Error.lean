import UnitaryQFT.Quotients.Orders
import UnitaryQFT.Inner.Estimates

/-! The approximation error adds once for each reciprocal factor. The number of factors is the total degree, independently of how the slots are grouped. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Quotients

variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}
open Select


open Multiplicity

theorem norm_coefficient (hp : 1 ≤ p) (hj : j < 2^p) :
    ‖coefficient p j‖ ≤ 1 := by
  rw [coefficient,identity hj,norm_div,Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · have hb : (entry p 0).2.val = 0 := by have := (entry_spec hj).2.2;omega
    simp [ratioB,portion,hb,limit]
  · have hz : ‖ratioB (entry p j)‖ ^ limit p ≤ 1 := pow_le_one₀ (norm_nonneg _) ((ratio_le hp (entry p j)).trans
      (by norm_num : (1:ℝ)/2 ≤ 1))
    have hh : (2:ℝ) ≤ ↑(j+1) := by exact_mod_cast (show 2 ≤ j+1 by omega)
    rw [div_le_one (by positivity)]
    exact (norm_sub_le _ _).trans (by rw [norm_one,norm_pow];linarith)

theorem power_gap {z y : ℂ} {δ : ℝ} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) (he : ‖z-y‖ ≤ δ)
    (n : ℕ) : ‖z^n-y^n‖ ≤ n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
    exact Inner.close_prod hz (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hy) he ih

theorem product_gap {δ : I → ℝ} {f g : I → ℂ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) (he : ∀ i, ‖f i-g i‖ ≤ δ i)
    (s : Finset I) : ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, δ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact Inner.close_prod (hf i) (by
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hg j)) (he i) ih

noncomputable def numerator (y : ListOf K p) :=
  ∏ j, (coefficient p j.val) ^ values y j

theorem factorial_error (hp : 2 ≤ p) (hg : g < 2^p)
    {x : ListOf g p} (h : degree x ≤ slots p) :
    ‖numerator (correct (slots p) x) - ∏ i, 1 / (↑(values x i).factorial : ℂ)‖ ≤
      (degree x:ℝ) * (1/2^limit p) := by
  let y := correct (slots p) x
  have ht := (Sampling.budget hp).limit
  have hu (j : Fin (slots p)) := norm_coefficient (by omega : 1 ≤ p) (j.isLt.trans_le ht)
  have hv (j : Fin (slots p)) : ‖1 / ((j.val+1:ℕ):ℂ)‖ ≤ 1 := by
    rw [norm_div,norm_one,Complex.norm_natCast,div_le_one (by positivity)]
    exact_mod_cast Nat.succ_pos j.val
  rw [←factorials (x:=values x) (K:=slots p) h]
  have he (j : Fin (slots p)) :=
    power_gap (hu j) (hv j) (error (by omega : 1 ≤ p) (j.isLt.trans_le ht)) (values y j)
  have hh (j : Fin (slots p)) : height (values x) j.val = values y j := (correct_val hg x j).symm
  simp only [hh]
  refine (product_gap (fun j => by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hu j))
    (fun j => by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hv j)) he univ).trans ?_
  rw [←sum_mul,←Nat.cast_sum]
  exact le_of_eq (by rw [show ∑ j, values y j = degree x from correct_total hg h])

end Quotients

end UnitaryQFT.Preprocessing.Wired
