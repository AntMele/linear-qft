import UnitaryQFT.Product.TransferProduct
import UnitaryQFT.Product.MaskPlane
import UnitaryQFT.Product.RepresentPhase
import UnitaryQFT.Product.ResidualTail

/-! Appendix G.4. The Fourier series of a displaced dyadic slice is
a mixture of product laws. The tail estimate uses absolute coefficients
and is valid even for complex-valued mixtures. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic Residual Represent
open scoped Classical ComplexConjugate
variable {M p D c r t : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

def slice (F : Grid (2^(2*p)) I → ℂ) (c : ℕ) (b : I → ℤ) (x : Grid M I) :=
  (∑ t : Grid M I, turn (- (∑ i, (b i:ℝ) * (delta (t i) (x i):ℝ)) / (M*2^(2*p))) *
    F (fun i => (c:Word (2*p)) * sampleX p t x i)) / Fintype.card (Grid M I)

omit [DecidableEq I] in
theorem turn_sum (x : I → ℝ) : turn (∑ i, x i) = ∏ i, turn (x i) := by
  generalize (univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,prod_insert h,turn_add,ih]

theorem signed_difference (u : Grid (2^(2*p)) I) (c : ℕ) (b : I → ℤ) (t x : Grid M I) :
    turn (- (∑ i, (b i:ℝ) * (delta (t i) (x i):ℝ)) / (M*2^(2*p))) *
      wave u (fun i => (c:Word (2*p)) * sampleX p t x i) =
    component M u c b (t+x) * conj (component M u c b t) := by
  rw [← sum_neg_distrib,sum_div,turn_sum,wave_prod,component,component,map_prod,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [signal,signal,Pi.add_apply,← tone_sub,mul_comm]
  rfl

theorem slice_expansion (F : Grid (2^(2*p)) I → ℂ) (c : ℕ) (b : I → ℤ) (x : Grid M I) :
    slice F c b x = ∑ u, coeff F u * ac (component M u c b) x := by
  simp only [slice,ac,← mul_div_assoc,← sum_div]
  congr 1
  conv_rhs => simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← inversion F,cut,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← signed_difference,mul_left_comm]

theorem coeff_scale (a : ℂ) (f : Grid M I → ℂ) (v : Grid M I) :
    coeff (fun x => a * f x) v = a * coeff f v := by
  simp only [coeff,mul_assoc,← mul_sum,mul_div_assoc]

theorem slice_law (F : Grid (2^(2*p)) I → ℂ) (c : ℕ) (b : I → ℤ) (v : Grid M I) :
    coeff (slice F c b) v = ∑ u, coeff F u * (law u c b v:ℂ) := by
  rw [show (slice F c b : Grid M I → ℂ) = _ from funext (slice_expansion F c b),
    coeff_sum (fun u x => coeff F u * ac (component M u c b) x)]
  simp_rw [coeff_scale,kernel_law]


theorem slice_mass (F : Grid (2^(2*p)) I → ℂ) (c : ℕ) (b : I → ℤ) :
    ∑ v : Grid M I, ‖coeff (slice F c b) v‖ ≤ ∑ u, ‖coeff F u‖ := by
  simp_rw [slice_law]
  refine (sum_le_sum fun v _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun u _ => ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (law_nonneg ..),
    ← mul_sum,law_total,mul_one]

theorem slice_tail (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    {b : I → ℤ} (hb : ∀ i, |(b i:ℝ)| ≤ M) (hc : c = 1 ∨ c = 2^p+1)
    {S : Finset (Grid M I)} (hS : ∀ v, ∑ i, count p D (v i) ≤ r+t → v ∈ S)
    {F : Grid (2^(2*p)) I → ℂ} (hm : ∑ u, ‖coeff F u‖ ≤ 1) :
    tail S (slice F c b) ≤ tail (Mask.sparse (2*p) I (dim D) r) F +
      penalty D (Fintype.card I) t := by
  let G := Mask.sparse (2*p) I (dim D) r
  let A := penalty D (Fintype.card I) t
  have ha : 0 ≤ A := by unfold A penalty; positivity
  unfold tail
  simp_rw [slice_law]
  refine (sum_le_sum fun v _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (law_nonneg ..),← mul_sum]
  have h (u : Grid (2^(2*p)) I) : ∑ v ∈ univ \ S, law u c b v ≤
      (if u ∈ univ \ G then (1:ℝ) else 0)+A := by
    split_ifs with h
    · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => law_nonneg ..)).trans
        ((law_total ..).le.trans (le_add_of_nonneg_right ha))
    rw [zero_add]
    have hu : u ∈ G := by simpa using h
    exact law_tail hp hD hw hb hc hS (by exact_mod_cast (mem_filter.mp hu).2)
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)).trans ?_
  simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,← sum_filter,← sum_mul]
  rw [show (univ.filter (fun u => u ∈ univ \ G)) = univ \ G by ext; simp]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hm ha).trans_eq (one_mul _))

end UnitaryQFT.Product.Transfer
