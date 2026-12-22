import UnitaryQFT.Crossing.Array

/-! Each valid nondecreasing list of k indices contributes one copy of the same product. The price includes the uniform probability of drawing this list. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}

noncomputable section
variable (h : Ready p q)
include h

omit h in
theorem avg_sub {A : Type} [Fintype A] (f g : A → ℂ) :
    avg (fun a => f a - g a) = avg f - avg g := by rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem total_error (hK : 2^p ≤ p*K) (k : ℕ) :
    ‖avg (kept (k:=k) (p:=p) (q:=q) K) - wanted p q^k‖ ≤ (k+1:ℝ)/2^(2^p) := by
  let f := row (p:=p) (q:=q)
  have he : avg (batch (k:=k) (p:=p) (q:=q)) = (avg f)^k := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      Lottery.avg_prod (X:=fun _ : Fin k => Draw p q) (fun _ => f)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (avg (batch (k:=k) (p:=p) (q:=q))) _).trans ?_
  rw [←avg_sub,he,add_comm (k:ℝ),add_div]
  refine add_le_add (avg_norm _ _ (by positivity) (batch_small h hK)) ?_
  have hm : ‖avg f‖ ≤ 1 := avg_norm f 1 (by norm_num) (row_le h)
  clear he
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_div]
    exact Inner.close_prod (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hm)
      (wanted_le h) ih (row_error h)

def orderTerm (p q m K k : ℕ) :=
  (∑ _ : Inverse.Ordered m k, avg (kept (k:=k) (p:=p) (q:=q) K)) / 2^(p*k)

theorem order_error (hK : 2^p ≤ p*K) (hm : m ≤ 2^p) (k : ℕ) :
    ‖orderTerm p q m K k - Inverse.term m (loss q) k‖ ≤ (k+1:ℝ)/2^(2^p) := by
  have ht : Inverse.term m (loss q) k =
      (∑ _ : Inverse.Ordered m k, wanted p q ^ k) / 2^(p*k) := by
    simp only [Inverse.term,wanted,mul_pow,←pow_mul,sum_const,nsmul_eq_mul]
    field_simp
  have hh : (Fintype.card (Inverse.Ordered m k):ℝ) ≤ 2^(p*k) := by
    exact_mod_cast ((ordered_le m k).trans (Nat.pow_le_pow_left hm k)).trans_eq (pow_mul _ _ _).symm
  rw [ht,orderTerm,←sub_div,←sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    norm_div,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_ofNat,
    div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^(p*k))]
  exact mul_le_mul hh (total_error h hK _) (norm_nonneg _) (by positivity)

end

end Crossing

end UnitaryQFT.Preprocessing.Wired
