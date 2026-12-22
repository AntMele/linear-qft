import HexagonV2.Correction.Budget

/-!
# Preparing and uncomputing the offsets

The preparation is supported on valid input offsets. Once we have
projected the output frequencies, uncomputation contributes the
retained scalar without amplifying any error in the polynomial.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q r g : ℕ}

open scoped Kronecker

variable {M W d p l : ℕ} [NeZero M]

def offsets (g : ℕ) {M : ℕ} (v : Op Unit (ZMod M)) : Ket (Words M g) :=
  fun k => ∏ i, v (k i) ()

theorem offsets_len (g : ℕ) {v : Op Unit (ZMod M)} (hv : vᴴ * v = 1) :
    len (offsets g v) = 1 := by
  have he := congrArg (fun A : Sq Unit => A () ()) hv
  have hc : ∑ i, ‖v i ()‖^2 = (1:ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_one,Matrix.mul_apply,
      conjTranspose_apply,Complex.star_def,Complex.conj_mul',Matrix.one_apply,if_true] using he
  have hh : len (offsets g v)^2 = 1 := by
    simp only [len_sq,offsets,norm_prod,← prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin g) (i : ZMod M) => ‖v i ()‖^2)]
    simp [hc]
  nlinarith [len_nonneg (offsets g v)]

theorem prep_iso (g : ℕ) (hp : 0 < W) (hw : W ≤ M) :
    IsIso (Overlap.attach g (window M W)) := by
  change IsIso (appendKet _ (offsets g (window M W)))
  exact append_iso (offsets_len g (window_gram hp hw))

def forward (M g : ℕ) [NeZero M] : Sq (Source M g) :=
  onRight (ZMod (M^(g+1))) (Overlap.parallel g (fourier M))

theorem forward_iso (M g : ℕ) [NeZero M] : IsIso (forward M g) :=
  (Overlap.parallel_iso _ (fourier_iso _)).onRight _

theorem forward_offsets (M g W : ℕ) [NeZero M] :
    forward M g * Overlap.attach g (window M W) = Overlap.attach g (transformed M W) := by
  ext ⟨y,k⟩ x
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [forward,onRight_apply,Overlap.attach,of_apply,ite_mul,zero_mul,← ite_sum_zero,
    sum_ite_eq',mem_univ,if_true,mul_ite,mul_zero]
  by_cases h : y = x
  · simp only [h,if_true,Overlap.parallel,of_apply,transformed,Matrix.mul_apply,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : Fin g) (j : ZMod M) =>
      fourier M (k i) j * window M W j ())).symm
  · simp [h]

theorem supported (M g W : ℕ) [NeZero M] :
    cutoff M g W * Overlap.attach g (window M W) = Overlap.attach g (window M W) := by
  ext b x
  rw [cutoff,diagonal_mul]
  by_cases h : allowed W b.2
  · simp [h]
  · have hh := h
    unfold allowed at hh
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have hz : (∏ j, window M W (b.2 j) ()) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [window,not_lt.mpr hi])
    simp [h,Overlap.attach,hz]

def compress (W : ℕ) (A : Sq (Source M g)) :=
  (Overlap.attach g (transformed M W))ᴴ * (A * Overlap.attach g (window M W))

theorem compress_projected (q r g : ℕ) :
    compress (2^r) (projected q r g) =
      (retained (2^q) (2^r) : ℂ)^g • fourier ((2^q)^(g+1)) := by
  rw [compress,projected,Matrix.mul_assoc _ (cutoff _ _ _),supported,Matrix.mul_assoc]
  exact erase_target _ _ _

theorem compress_error (hp : 0 < W) (hw : W ≤ M) (A B : Sq (Source M g)) :
    ‖compress W A - compress W B‖ ≤ ‖A - B‖ := by
  have hs := prep_iso g hp hw
  have ht := (forward_iso M g).mul hs
  rw [forward_offsets] at ht
  rw [compress,compress,← Matrix.mul_sub,← Matrix.sub_mul]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  refine (mul_le_of_le_one_left (norm_nonneg _) (iso_op_le ht)).trans ?_
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (iso_op_le hs))

def raw (q r g d : ℕ) :=
  compress (2^r) ((7/8:ℂ) • polynomial q r g d)

theorem raw_error (hl : 1 ≤ l) (hg : g ≤ 2^l) (hq : r + 96*l ≤ q)
    (hd : p+1 ≤ 90*l*(d+1)) :
    ‖raw q r g d - (Overlap.scalar (2^q) g (2^r) : ℂ) • fourier ((2^q)^(g+1))‖ ≤
      1/(2:ℝ)^p := by
  have hr : 2^r ≤ (2:ℕ)^q := Nat.pow_le_pow_right (by decide) (by omega)
  have he : compress (2^r) ((7/8:ℂ) • projected q r g) =
      (Overlap.scalar (2^q) g (2^r) : ℂ) • fourier ((2^q)^(g+1)) := by
    rw [compress,Matrix.smul_mul,Matrix.mul_smul,← compress,compress_projected,smul_smul]
    simp [Overlap.scalar]
  rw [← he,raw]
  apply (compress_error (by positivity) hr _ _).trans
  rw [← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
    (polynomial_error hl hg hq hd)

end HexagonV2.Correction
