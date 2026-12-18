import LinearQFT.Quantum.Density

/-! A contraction attains the dual bound, even if some singular values vanish. -/

noncomputable section
namespace LinearQFT.NormCheck
open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def diagR (s : A → ℝ) : Sq A := diagonal (fun i => (s i : ℂ))

omit [DecidableEq A] in
theorem square (T : Sq A) (v : Ket A) :
    (len (T *ᵥ v) : ℂ) ^ 2 = star v ⬝ᵥ ((Tᴴ * T) *ᵥ v) := by
  rw [len_sq_complex,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]

omit [DecidableEq A] in
theorem gram_op {T : Sq A} (h : OpLE (Tᴴ * T) 1) : OpLE T 1 := by
  intro v
  have he := h.pair v v
  rw [← square,norm_pow,Complex.norm_of_nonneg (len_nonneg _),one_mul,← sq] at he
  rw [one_mul]
  exact le_of_sq_le_sq he (len_nonneg _)

theorem diag_op {s : A → ℝ} (h : ∀ i, |s i| ≤ 1) : OpLE (diagR s) 1 := by
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [len_sq,len_sq]
  refine sum_le_sum fun i _ => ?_
  have hd : (diagR s *ᵥ v) i = (s i:ℂ)*v i := by
    simp [diagR,Matrix.mulVec,dotProduct,diagonal_apply,ite_mul]
  rw [hd,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (h i)) _

theorem normalized {T : Sq A} {s : A → ℝ} (he : Tᴴ*T = diagR s * diagR s) :
    ∃ V : Sq A, OpLE V 1 ∧ Vᴴ * T = diagR s := by
  let d := diagR (fun i => (s i)⁻¹)
  have hd : dᴴ = d := by
    ext i j
    by_cases h : i = j <;> simp [d,diagR,h,Ne.symm]
  have hv : (T*d)ᴴ * T = diagR s := by
    rw [conjTranspose_mul,hd,Matrix.mul_assoc,he]
    simp only [d,diagR,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : s i = 0
    · simp [h]
    · rw [Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast h),one_mul]
  refine ⟨T*d,gram_op ?_,hv⟩
  rw [← Matrix.mul_assoc,hv]
  have hh : diagR s * d = diagR (fun i => if s i = 0 then 0 else 1) := by
    simp only [d,diagR,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [h]
  rw [hh]
  apply diag_op
  intro i
  split <;> simp

end LinearQFT.NormCheck
