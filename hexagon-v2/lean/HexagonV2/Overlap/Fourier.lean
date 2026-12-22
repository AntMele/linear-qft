import HexagonV2.Overlap.Phase
import LinearQFT.Quantum.Gram

/-!
# Normalized transforms on cyclic words

The normalization agrees with the QFT used in the physical gate model.
The tensor formula applies to any number of disjoint equal registers.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

open Matrix
open scoped Kronecker

def scale (N : ℕ) : ℂ := ↑((Real.sqrt (N:ℝ))⁻¹)

@[simp] theorem conj_scale (N : ℕ) : conj (scale N) = scale N := by simp [scale]

theorem scale_sq (N : ℕ) : scale N * scale N = (N:ℂ)⁻¹ := by
  rw [← sq,scale,← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity)]
  simp

theorem scale_mul (A B : ℕ) : scale (A*B) = scale A * scale B := by
  simp [scale,Real.sqrt_mul (Nat.cast_nonneg (α:=ℝ) A),mul_comm]

theorem scale_pow (A B : ℕ) : scale (A^B) = scale A ^ B := by
  induction B with
  | zero => simp [scale]
  | succ B ih => rw [pow_succ,scale_mul,ih,pow_succ]

theorem norm_scale (N : ℕ) : ‖scale N‖^2 = (N:ℝ)⁻¹ := by
  rw [sq,← norm_mul,scale_sq,norm_inv,Complex.norm_natCast]

def fourier (N : ℕ) [NeZero N] : Sq (ZMod N) :=
  of fun y x => scale N * ZMod.stdAddChar (x*y)

theorem qubit_fourier (n : ℕ) : fourier (2^n) = qft n := by
  ext i j
  simp [fourier,scale,qft,sc,χ]

theorem orthogonal (t : ZMod M) :
    ∑ i : ZMod M, ZMod.stdAddChar (t*i) = if t=0 then (M:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)

theorem fourier_gram : (fourier M)ᴴ * fourier M = 1 := by
  ext i j
  have hc (k : ZMod M) : conj (fourier M k i) * fourier M k j =
      (M:ℂ)⁻¹ * ZMod.stdAddChar ((j-i)*k) := by
    rw [sub_mul,sub_eq_add_neg]
    simp only [fourier,of_apply,map_mul,conj_scale,
      AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,← scale_sq]
    ring
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,hc,← mul_sum,
    orthogonal,sub_eq_zero,Matrix.one_apply]
  by_cases h : i = j
  · have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    simp [h,hm]
  · simp [h,Ne.symm h]

def parallel {A B : Type} (g : ℕ) (u : Op A B) : Op (Fin g → A) (Fin g → B) :=
  of fun y x => ∏ i, u (y i) (x i)

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] [Fintype C] in
theorem parallel_mul (g : ℕ) (v : Op B C) (u : Op A B) :
    parallel g v * parallel g u = parallel g (v * u) := by
  ext y x
  simp only [parallel,Matrix.mul_apply,of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin g) (b : B) => v (y i) b * u b (x i))).symm

omit [Fintype A] [Fintype B] in
theorem parallel_adj (g : ℕ) (u : Op A B) : (parallel g u)ᴴ = parallel g uᴴ := by
  ext y x
  simp [parallel]

omit [Fintype A] in
theorem parallel_id (g : ℕ) [DecidableEq A] : parallel g (1 : Sq A) = 1 := by
  ext i j
  simp [parallel,Matrix.one_apply,Fintype.prod_ite_zero,funext_iff]

theorem parallel_iso (g : ℕ) [DecidableEq A] {u : Op A B} (h : IsIso u) :
    IsIso (parallel g u) := by
  apply isIso_gram
  rw [parallel_adj,parallel_mul,h.gram,parallel_id]

theorem tensor_iso [DecidableEq A] [DecidableEq B] {u : Sq A} {v : Sq B}
    (hu : IsIso u) (hv : IsIso v) : IsIso (u ⊗ₖ v) := by
  apply isIso_gram
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hu.gram,hv.gram,one_kronecker_one]

end HexagonV2.Overlap
