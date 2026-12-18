import LinearQFT.Quantum.Polar
import LinearQFT.Fourier.QFT

/-! For a matrix with orthogonal columns, the sum of column lengths is the exact dual norm. -/

noncomputable section
namespace LinearQFT.NormCheck
open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem entry (X : Sq A) (i : A) :
    star (basis i) ⬝ᵥ (X *ᵥ basis i) = X i i := by
  rw [basis,mulVec_single_one]
  simp [dotProduct,Pi.single_apply,ite_mul,apply_ite star]

theorem column {T : Sq A} {s : A → ℝ} (hs : ∀ i, 0 ≤ s i)
    (he : Tᴴ*T = diagR s * diagR s) (i : A) : len (T *ᵥ basis i) = s i := by
  have hh := square T (basis i)
  rw [entry,he,diagR,diagonal_mul_diagonal,diagonal_apply_eq,← sq] at hh
  have hr : len (T *ᵥ basis i)^2 = s i ^ 2 := by exact_mod_cast hh
  nlinarith [len_nonneg (T *ᵥ basis i),hs i]

theorem trace_diag (s : A → ℝ) : (diagR s).trace = ((∑ i, s i : ℝ) : ℂ) := by
  simp [diagR,Matrix.trace_diagonal]

theorem dual {T : Sq A} {s : A → ℝ} (hs : ∀ i, 0 ≤ s i)
    (he : Tᴴ*T = diagR s * diagR s) (d : ℝ) :
    TraceLE T d ↔ ∑ i, s i ≤ d := by
  constructor
  · intro h
    obtain ⟨V,hv,hv'⟩ := normalized he
    have hu := h Vᴴ (hv.adjoint (by norm_num))
    rw [hv',trace_diag,Complex.norm_of_nonneg (sum_nonneg (fun i _ => hs i))] at hu
    exact hu
  · intro hd M hm
    rw [Matrix.trace]
    refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum ?_) hd)
    intro i _
    have hi := hm.pair (basis i) (T *ᵥ basis i)
    rw [mulVec_mulVec,entry,len_basis,column hs he,one_mul,one_mul] at hi
    exact hi

omit [DecidableEq A] in
theorem unitary_right (X U : Sq A) (h : IsIso U) {d : ℝ} (hx : TraceLE X d) :
    TraceLE (X * U) d := by
  intro M hm
  rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  exact hx _ (by simpa only [one_mul] using h.op.mul hm (by norm_num))

end LinearQFT.NormCheck
