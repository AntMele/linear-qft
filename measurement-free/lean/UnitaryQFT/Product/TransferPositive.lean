import UnitaryQFT.Product.TransferKernel
import UnitaryQFT.Product.TransferResidual

/-! Appendix G.4. The Fourier coefficients remain nonnegative after
the second autocorrelation and both changes of modulus. The absolute
tail estimates in TransferBudget also hold without this positivity. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic Residual
open scoped Classical ComplexConjugate
variable {M p : ℕ} [NeZero M] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

local notation "G" => Grid M I

def Positive (f : G → ℂ) := ∀ u, ∃ r : ℝ, 0 ≤ r ∧ coeff f u = r

theorem positive_shared (f : J → G → ℂ) : Positive (shared f) := by
  intro u
  exact ⟨_,sum_nonneg fun _ _ => sq_nonneg _,coeff_shared f u⟩

theorem positive_average {f : J → G → ℂ} (h : ∀ j, Positive (f j)) :
    Positive (fun x => (∑ j, f j x) / Fintype.card J) := by
  intro u
  choose r hr he using fun j => h j u
  refine ⟨(∑ j, r j)/Fintype.card J,div_nonneg (sum_nonneg fun _ _ => hr _) (by positivity),?_⟩
  rw [coeff_avg f]
  simp only [he,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]

theorem positive_product {f g : G → ℂ} (hf : Positive f) (hg : Positive g) :
    Positive (fun x => f x * conj (g x)) := by
  intro u
  choose r hr he using hf
  choose s hs hq using hg
  refine ⟨∑ v, r (u+v)*s v, sum_nonneg fun _ _ => mul_nonneg (hr _) (hs _),?_⟩
  rw [product_coeff]
  simp only [he,hq,Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul]

theorem positive_slice {F : Grid (2^(2*p)) I → ℂ} (h : Positive F) (c : ℕ) (b : I → ℤ) :
    Positive (slice F c b : G → ℂ) := by
  intro v
  choose r hr he using h
  refine ⟨∑ u, r u * law u c b v, sum_nonneg fun _ _ => mul_nonneg (hr _) (law_nonneg ..),?_⟩
  rw [slice_law]
  simp only [he,Complex.ofReal_sum,Complex.ofReal_mul]

theorem positive_second {A : G → G → ℂ}
    (h : ∀ y, Positive (fun x => A x y)) :
    (∀ y, Positive (fun x => second A x y)) ∧ ∀ x, Positive (second A x) := by
  constructor
  · intro y
    exact positive_average (f:=fun t x => A x (t+y) * conj (A x t))
      (fun t => positive_product (h (t+y)) (h t))
  intro x v
  exact ⟨_,sq_nonneg _,coeff_ac (A x) v⟩

theorem positive_residual {A : Grid (2^(2*p)) I → Grid (2^(2*p)) I → ℂ}
    (h : ∀ y, Positive (fun x => A x y)) :
    (∀ y : G, Positive (fun x => Represent.residual p (second A) x y)) ∧
    ∀ x : G, Positive (Represent.residual p (second A) x) := by
  obtain ⟨hx,hy⟩ := positive_second h
  constructor
  · intro y
    rw [residual_left]
    exact positive_average (f:=fun u => slice
      (fun X => second A X (Represent.sampleY p u y)) 1
      (fun i => Represent.delta (u i) (y i))) (fun _ => positive_slice (hx _) _ _)
  intro x
  rw [residual_right]
  exact positive_average (f:=fun t => slice (second A (Represent.sampleX p t x)) (2^p+1)
    (fun i => Represent.delta (t i) (x i))) (fun _ => positive_slice (hy _) _ _)

end UnitaryQFT.Product.Transfer
