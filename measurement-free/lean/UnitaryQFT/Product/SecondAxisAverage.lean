import UnitaryQFT.Product.TransferPerturb

/-! Appendix G.3. Averaging over masks and shifts preserves a uniform
bound on Fourier tail energy. When summing the accepted transcripts
without normalization we pay the square of their number. -/
noncomputable section
namespace UnitaryQFT.Product.SecondAxis
open LinearQFT Finset Residual
open scoped Classical ComplexConjugate
variable {M : ℕ} [NeZero M] {I J : Type} [Fintype I] [DecidableEq I]

local notation "G" => Grid M I

def avg {K : Type} [Fintype K] (f : K → ℂ) := (∑ j, f j) / Fintype.card K

theorem finite_coeff (S : Finset J) (f : J → G → ℂ) (u : G) :
    coeff (fun x => ∑ i ∈ S, f i x) u = ∑ i ∈ S, coeff (f i) u := by
  simp only [coeff,sum_mul]
  rw [sum_comm,sum_div]

theorem square_sum (S : Finset J) (f : J → ℂ) :
    ‖∑ j ∈ S, f j‖^2 ≤ S.card * ∑ j ∈ S, ‖f j‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun j => ‖f j‖)

theorem finite_energy (T : Finset G) (S : Finset J) (f : J → G → ℂ)
    {e : ℝ} (h : ∀ i ∈ S, energy T (f i) ≤ e) :
    energy T (fun x => ∑ i ∈ S, f i x) ≤ (S.card:ℝ)^2*e := by
  unfold energy at *
  simp_rw [finite_coeff S f]
  refine (sum_le_sum (fun u _ => square_sum S (fun i => coeff (f i) u))).trans ?_
  rw [← mul_sum,sum_comm]
  have he := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at he
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem avg_energy [Fintype J] [Nonempty J] (T : Finset G) (f : J → G → ℂ)
    {e : ℝ} (h : ∀ i, energy T (f i) ≤ e) :
    energy T (fun x => avg (fun i => f i x)) ≤ e := by
  have he := finite_energy T univ f (fun i _ => h i)
  rw [card_univ] at he
  unfold energy at *
  simp only [avg,coeff_avg f,norm_div,div_pow,Complex.norm_natCast,← sum_div]
  rw [div_le_iff₀ (by positivity),mul_comm]
  simp_rw [coeff_sum f] at he
  exact he

theorem avg_mul_conj [Fintype J] (f g : J → ℂ) :
    avg f * conj (avg g) = avg (fun r => avg (fun s => f r * conj (g s))) := by
  simp only [avg,map_div₀,map_sum,map_natCast,← sum_div,← mul_sum,← sum_mul]
  ring

theorem energy_unit (S : Finset G) (f : G → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    energy S (fun x => z * f x) = energy S f := by
  simp only [energy,Transfer.coeff_scale,norm_mul,hz,one_mul]

end UnitaryQFT.Product.SecondAxis
