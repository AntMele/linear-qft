import UnitaryQFT.Product.TransferCover

/-! Appendix G.4. The Fourier coefficients of a single displaced
frequency are products of one-dimensional probability masses. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic Residual
open scoped Classical ComplexConjugate
variable {M p D c n r t : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

theorem wave_prod (u x : Grid M I) :
    wave u x = ∏ i, ZMod.stdAddChar (u i * x i) := by
  change ZMod.stdAddChar (∑ i, u i * x i) = _
  generalize (univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sum_insert h,prod_insert h,AddChar.map_add_eq_mul,ih]

def component (M : ℕ) [NeZero M] (u : Grid (2^(2*p)) I) (c : ℕ) (b : I → ℤ)
    (x : Grid M I) := ∏ i, signal M (u i) c (b i) (x i)

def law (u : Grid (2^(2*p)) I) (c : ℕ) (b : I → ℤ) (v : Grid M I) :=
  ∏ i, prob (signal M (u i) c (b i)) (v i)

theorem coeff_component (u : Grid (2^(2*p)) I) (c : ℕ) (b : I → ℤ) (v : Grid M I) :
    coeff (component M u c b) v = ∏ i, axis (signal M (u i) c (b i)) (v i) := by
  let f (i : I) (x : ZMod M) := signal M (u i) c (b i) x * ZMod.stdAddChar (v i * -x)
  have he (x : Grid M I) : component M u c b x * wave v (-x) = ∏ i, f i (x i) := by
    rw [component,wave_prod,← prod_mul_distrib]
    rfl
  unfold coeff
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  simp only [axis,prod_div_distrib,prod_const,card_univ,Grid,Fintype.card_fun,ZMod.card,Nat.cast_pow]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  refine sum_congr rfl fun x _ => ?_
  change _ = ZMod.stdAddChar (-x * v i) * signal M (u i) c (b i) x
  rw [mul_comm (-x),mul_comm]

theorem kernel_law (u : Grid (2^(2*p)) I) (c : ℕ) (b : I → ℤ) (v : Grid M I) :
    coeff (ac (component M u c b)) v = (law u c b v : ℂ) := by
  rw [coeff_ac,coeff_component,norm_prod,← prod_pow]
  rfl

omit [DecidableEq I] in
theorem law_nonneg (u : Grid (2^(2*p)) I) (c : ℕ) (b : I → ℤ) (v : Grid M I) :
    0 ≤ law u c b v := prod_nonneg fun _ _ => prob_nonneg _ _

theorem law_total (u : Grid (2^(2*p)) I) (c : ℕ) (b : I → ℤ) :
    ∑ v : Grid M I, law u c b v = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun i => prob (signal M (u i) c (b i)))]
  exact prod_eq_one fun _ _ => prob_total (fun _ => tone_unit ..)

theorem moment_prod (hp : M+1 = 2^p) (hw : 2 ≤ M)
    (u : Grid (2^(2*p)) I) (b : I → ℤ) :
    ∑ v : Grid M I, law u c b v * (3/2:ℝ)^(∑ i, (extra D (u i) c (b i) (v i)).card) ≤
      (1+24*(D:ℝ)^2)^(Fintype.card I) := by
  let f (i : I) (x : ZMod M) :=
    prob (signal M (u i) c (b i)) x * (3/2:ℝ)^(extra D (u i) c (b i) x).card
  simp only [law,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum f]
  simpa only [prod_const,card_univ] using
    prod_le_prod (s:=univ) (f:=fun i => ∑ x, f i x)
      (fun i _ => sum_nonneg fun _ _ => mul_nonneg (prob_nonneg _ _) (by positivity))
      (fun i _ => moment (D:=D) (c:=c) hp hw (u i) (b i))

def penalty (D k t : ℕ) := (1+24*(D:ℝ)^2)^k / (3/2:ℝ)^t

theorem law_tail (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    {b : I → ℤ} (hb : ∀ i, |(b i:ℝ)| ≤ M) (hc : c = 1 ∨ c = 2^p+1)
    {S : Finset (Grid M I)} (hS : ∀ v, ∑ i, count p D (v i) ≤ r+t → v ∈ S)
    {u : Grid (2^(2*p)) I} (hu : Mask.weight (dim D) u ≤ r) :
    ∑ v ∈ univ \ S, law u c b v ≤ penalty D (Fintype.card I) t := by
  let L (v : Grid M I) := ∑ i, (extra D (u i) c (b i) (v i)).card
  rw [penalty,le_div_iff₀ (by positivity),sum_mul]
  calc
    _ ≤ ∑ v ∈ univ \ S, law u c b v * (3/2:ℝ)^L v := by
      refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) ?_) (law_nonneg ..)
      have hl := cover hp hD hw hb hc u v
      have hh := mt (hS v) (mem_sdiff.mp hv).2
      unfold L
      omega
    _ ≤ ∑ v, law u c b v * (3/2:ℝ)^L v := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (law_nonneg ..) (by positivity))
    _ ≤ _ := moment_prod hp (by omega) _ _

end UnitaryQFT.Product.Transfer
