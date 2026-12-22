import UnitaryQFT.Crossing.Orders

/-! The accepted samples give the truncated inverse. Multiplying by the actual comparison overlap cancels the scale up to exponentially small error. -/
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

theorem evaluated (ht : Budget p K) (hm : m ≤ 2^p) :
    avg (trial (p:=p) (q:=q) (K:=K) m) = (63/64:ℂ)*sumTerms p q m K := by
  let f := fun v : Word p × ListOf K p q => piece m (v.1.val+1) v.2
  have he (v : Word 6) : avg (fun z : Word 6 × Word p × ListOf K p q => trial m (v,z)) =
      if v = 0 then (0+63*avg f)/64 else 1 := by
    by_cases hv : v = 0
    · rw [avg_pairs,if_pos hv]
      have hh (u : Word 6) : avg (fun z : Word p × ListOf K p q => trial m (v,u,z)) =
          if u = 0 then 0 else avg f := by
        by_cases hu : u = 0 <;> simp [hv,hu,trial,f,avg_constant]
      simp only [hh,toss]
    · simp [hv,trial,avg_constant]
  rw [avg_pairs]
  simp only [he]
  unfold f
  rw [toss,positive_avg h ht hm,sumTerms]
  ring

omit h in
theorem overlap_le (q m : ℕ) : ‖(1-(loss q:ℂ))^m‖ ≤ 1 := by
  have hh : 1-(loss q:ℂ) = ((1-loss q:ℝ):ℂ) := by push_cast;rfl
  rw [norm_pow,hh,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (loss_le_one q))]
  exact pow_le_one₀ (sub_nonneg.mpr (loss_le_one q)) (by linarith [loss_nonneg q])

theorem normalize (ht : Budget p K) (hm : m ≤ 2^p) :
    ‖avg (trial (p:=p) (q:=q) (K:=K) m) * (1-(loss q:ℂ))^m - 63/64‖ ≤
      (2:ℝ)^2*(2^p)^2 * Correction.tol 1 p := by
  let v := (1-(loss q:ℂ))^m
  have hv : v ≠ 0 := by
    apply pow_ne_zero
    intro he
    have hu := tiny h
    rw [←sub_eq_zero.mp he,norm_one] at hu
    exact hu.false
  rw [evaluated h ht hm]
  change ‖_ * v - _‖ ≤ _
  rw [show (63/64:ℂ)*sumTerms p q m K * v - 63/64 =
      (63/64:ℂ)*((sumTerms p q m K-1/v)*v) by rw [sub_mul,div_mul_cancel₀ _ hv];ring,
      norm_mul,norm_mul,norm_sub_rev]
  exact (mul_le_of_le_one_left (by positivity) (show ‖(63/64:ℂ)‖ ≤ 1 by norm_num)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (overlap_le _ _)).trans (sum_error h ht hm))

end

end Crossing

end UnitaryQFT.Preprocessing.Wired
