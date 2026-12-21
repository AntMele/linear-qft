import UnitaryQFT.Product.Autocorrelation

/-! Spectral tails after the second correlation. In the first variable,
both factors must be controlled, whereas in the second variable
averaging squares the Fourier coefficients directly. -/
noncomputable section
namespace UnitaryQFT.Product.Residual
open Finset
open scoped ComplexConjugate
variable {M : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]
  {J : Type} [Fintype J]

local notation "G" => Grid M I

theorem product_coeff (f g : G → ℂ) (u : G) :
    coeff (fun x => f x * conj (g x)) u =
    ∑ v, coeff f (u+v) * conj (coeff g v) := by
  have he (x : G) : f x * conj (g x) =
      ∑ v, f x * (conj (coeff g v) * wave v (-x)) := by
    conv => lhs; rw [← inversion g x]
    simp only [cut,map_sum,map_mul,conjugate,mul_sum]
  simp_rw [he]
  rw [coeff_sum (fun v x => f x * (conj (coeff g v) * wave v (-x)))]
  refine sum_congr rfl fun v _ => ?_
  have hw (x : G) : wave (u+v) (-x) = wave u (-x) * wave v (-x) := by
    rw [wave,add_dotProduct,AddChar.map_add_eq_mul]
    rfl
  conv => rhs; lhs; unfold coeff
  rw [coeff,div_mul_eq_mul_div,sum_mul]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [hw]
  ring

theorem shifted_sum (S T : Finset G) (v : G) (f : G → ℝ)
    (hf : ∀ u, 0 ≤ f u) (h : ∀ u, u ∈ S → u-v ∈ T) :
    ∑ u ∈ univ \ T, f (u+v) ≤ ∑ u ∈ univ \ S, f u := by
  have hi : (univ \ T).image (· + v) ⊆ univ \ S := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact mem_sdiff.mpr ⟨mem_univ _, fun he => (mem_sdiff.mp hu).2 (by simpa using h _ he)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun u _ _ => hf u))
  rw [sum_image (by intro a _ b _ he; exact add_right_cancel he)]

theorem tail_product {S T : Finset G} (h : ∀ u ∈ S, ∀ v ∈ S, u-v ∈ T)
    {f g : G → ℂ} (hf : ∑ u, ‖coeff f u‖ ≤ 1) (hg : ∑ u, ‖coeff g u‖ ≤ 1) :
    tail T (fun x => f x * conj (g x)) ≤ tail S f + tail S g := by
  unfold tail
  simp_rw [product_coeff]
  refine (sum_le_sum fun u _ => norm_sum_le _ _).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  rw [sum_comm]
  let a := fun v => ∑ u ∈ univ \ T, ‖coeff f (u+v)‖ * ‖coeff g v‖
  change (∑ v, a v) ≤ _
  rw [← sum_add_sum_compl S a]
  apply add_le_add
  · have hb := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun v _ _ => norm_nonneg (coeff g v))
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity) (hb.trans hg))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    unfold a
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (shifted_sum S T v _ (fun _ => norm_nonneg _) (fun u hu => h u hu v hv)) (norm_nonneg _)
  · rw [compl_eq_univ_sdiff]
    refine sum_le_sum fun v _ => ?_
    unfold a
    rw [← sum_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    refine le_trans ?_ hf
    have := shifted_sum ∅ T v (fun u => ‖coeff f u‖) (fun _ => norm_nonneg _) (by simp)
    simpa using this

theorem tail_average [Nonempty J] (S : Finset G) (f : J → G → ℂ) {ε : ℝ}
    (h : ∀ j, tail S (f j) ≤ ε) :
    tail S (fun x => (∑ j, f j x) / Fintype.card J) ≤ ε := by
  unfold tail
  simp only [coeff_avg,norm_div,Complex.norm_natCast,← sum_div]
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := J))]
  refine (sum_le_sum fun u _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  simpa [tail,mul_comm] using sum_le_sum (s:=univ) (fun j _ => h j)

def second (A : G → G → ℂ) (x : G) := ac (A x)

theorem second_tails {S T V : Finset G} (h : ∀ u ∈ S, ∀ v ∈ S, u-v ∈ T)
    (A : G → G → ℂ) {ε δ : ℝ}
    (hm : ∀ y, ∑ u, ‖coeff (fun x => A x y) u‖ ≤ 1)
    (hx : ∀ y, tail S (fun x => A x y) ≤ ε)
    (hy : ∀ x, ∑ v ∈ univ \ V, ‖coeff (A x) v‖^2 ≤ δ) :
    (∀ y, tail T (fun x => second A x y) ≤ 2*ε) ∧ (∀ x, tail V (second A x) ≤ δ) := by
  constructor
  · intro y
    apply tail_average T (fun t x => A x (t+y) * conj (A x t))
    intro t
    rw [two_mul]
    exact (tail_product h (hm (t+y)) (hm t)).trans (add_le_add (hx _) (hx _))
  · intro x
    simp only [tail,second,coeff_ac,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm]
    exact hy x

end UnitaryQFT.Product.Residual
