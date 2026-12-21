import UnitaryQFT.Product.AxisTransform

/-! A cyclic lift whose base matchings are translations. The second
Fourier transform diagonalizes every nontrivial and trivial mode. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset
open scoped Classical
variable {n p b g : ℕ} [NeZero n] [NeZero p] {X C : Type} [Fintype X]

abbrev Pair (n p : ℕ) := ZMod n × ZMod p

def phi (k u : Pair n p) : ℂ :=
  ZMod.stdAddChar (-(u.1*k.1)) * ZMod.stdAddChar (-(u.2*k.2))

theorem phi_norm (k u : Pair n p) : ‖phi k u‖ ≤ 1 := by
  simp [phi,ZMod.stdAddChar_apply]

theorem phi_sum (k : Pair n p) (h : k ≠ 0) : ∑ u, phi k u = 0 := by
  have he {r : ℕ} [NeZero r] (t : ZMod r) :
      ∑ i, ZMod.stdAddChar (-(i*t)) = if -t=0 then (r:ℂ) else 0 := by
    simpa only [neg_mul,mul_comm t] using char_sum (-t)
  rw [Fintype.sum_prod_type]
  simp only [phi,← mul_sum,← sum_mul,he,neg_eq_zero]
  split_ifs with h₁ h₂ h₂
  · exact (h (Prod.ext h₁ h₂)).elim
  all_goals simp

def graph (e : X ≃ ZMod n) (s : Ports b → Pair n p) (C : Type) : Net p b X C where
  src i := move e (s i).1
  shift i _ := (s i).2
  alpha _ _ := ∅
  beta _ _ := ∅

theorem mode_ft (e : X ≃ ZMod n) (s : Ports b → Pair n p) (i : Fin 5)
    (j : ZMod p) (k : ZMod n) (x : X → ℂ) :
    ft e ((graph e s C).mode i j x) k =
      (∑ l : Fin (degree b i), phi (k,j) (s ⟨i,l⟩)) * ft e x k := by
  simp only [ft,Net.mode,graph,Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun l _ => ?_
  have h := ft_shift e x (s ⟨i,l⟩).1 k
  let c := ZMod.stdAddChar (-((s ⟨i,l⟩).2*j))
  calc
    _ = c * ft e (x ∘ move e (s ⟨i,l⟩).1) k := by
      rw [ft,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by rw [h]; unfold c phi ft; ring

theorem energy (e : X ≃ ZMod n) (s : Ports b → Pair n p)
    (h : ∀ i, ∀ u : Pair n p, u ≠ 0 →
      ‖∑ l : Fin (degree b i), phi u (s ⟨i,l⟩)‖ ≤ g*Real.sqrt (degree b i)) :
    (graph e s C).spectral g := by
  apply Net.spectral_of_modes
  intro i j y hz
  have he (k : ZMod n) : ‖ft e ((graph e s C).mode i j y) k‖^2 ≤
      (g:ℝ)^2*degree b i * ‖ft e y k‖^2 := by
    rw [mode_ft]
    by_cases h' : (k,j) = (0 : Pair n p)
    · have h₁ : k = 0 := congrArg Prod.fst h'
      have h₂ : j = 0 := congrArg Prod.snd h'
      simp [ft,h₁,hz h₂]
    rw [norm_mul,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hu := pow_le_pow_left₀ (norm_nonneg _) (h i _ h') 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hu
    exact hu
  have hu := sum_le_sum (s := univ) (fun k _ => he k)
  rw [← mul_sum,parseval,parseval,mul_left_comm _ (n:ℝ)] at hu
  exact le_of_mul_le_mul_left hu (by exact_mod_cast NeZero.pos n)

end UnitaryQFT.Product.Cyclic.Sample
