import UnitaryQFT.Product.RepresentCorrelation
import UnitaryQFT.Product.ResidualMask

/-! A compiled amplitude array automatically satisfies the norm and
Fourier mass bounds used in the first correlation. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open LinearQFT LinearQFT.Circuit Finset Matrix Cyclic.Modular
open scoped Matrix.Norms.L2Operator
variable {A J I : Type} [Reg A] [Reg J] [Fintype A] [Fintype J] [Fintype I]
  [DecidableEq A] [DecidableEq J] [DecidableEq I] {g m : ℕ}

local notation "G" => W m I

theorem transcript_norm {U : Sq (A × J)} (hu : Compiles U g) (a : A) :
    ∑ j : J, ‖U (a,j) (a,zeros J)‖^2 ≤ 1 := by
  have hh := (op_norm_iff U (by norm_num : (0:ℝ) ≤ 1)).mpr hu.contract (basis (a,zeros J))
  rw [len_basis,one_mul] at hh
  have hv := pow_le_one₀ (len_nonneg _) hh (n:=2)
  rw [len_sq,mul_basis,Fintype.sum_prod_type] at hv
  exact (single_le_sum (f:=fun i => ∑ j : J, ‖U (i,j) (a,zeros J)‖^2)
    (fun _ _ => by positivity) (mem_univ a)).trans hv

theorem transcript_mass (f : G → G → J → G → ℂ)
    {U : Sq ((G × G × G) × J)} (hu : Compiles U g)
    (he : ∀ x y z j, U ((x,y,z),j) ((x,y,z),zeros J) = wave x y * f z y j x)
    (y : G) : ∑ u, ‖coeff (fun x => mixed f x y) u‖ ≤ 1 := by
  apply Residual.shared_average (fun z => f z y)
  intro z x
  simpa only [he,norm_mul,wave_norm,one_mul] using transcript_norm hu (x,y,z)

theorem mixed_norm (f : G → G → J → G → ℂ)
    {U : Sq ((G × G × G) × J)} (hu : Compiles U g)
    (he : ∀ x y z j, U ((x,y,z),j) ((x,y,z),zeros J) = wave x y * f z y j x)
    (x y : G) : ‖mixed f x y‖ ≤ 1 := by
  rw [← inversion (fun t => mixed f t y) x,cut]
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,wave_norm,mul_one] using transcript_mass f hu he y

omit [DecidableEq J] [Reg J] in
theorem mixed_tail (f : G → G → J → G → ℂ) (S : Finset G)
    {ε : ℝ} (h : ∀ z y, ∑ j, ∑ u ∈ univ \ S, ‖coeff (f z y j) u‖^2 ≤ ε)
    (y : G) : tail S (fun x => mixed f x y) ≤ ε := by
  apply Residual.tail_average S (fun z => Residual.shared (f z y))
  intro z
  rw [Residual.tail_shared]
  exact h z y

end UnitaryQFT.Product.Represent
