import LinearQFT.Quantum.Tensor

/-! Polarization, completeness of the branch operators and exact pure outputs. -/

noncomputable section
namespace LinearQFT
open Matrix Finset

variable {A B I : Type} [Fintype A] [Fintype B]

theorem quadratic_zero {M : Sq A} (hz : ∀ x : Ket A, star x ⬝ᵥ M *ᵥ x = 0) : M = 0 := by
  classical
  have hadd (x y : Ket A) : star x ⬝ᵥ M *ᵥ y + star y ⬝ᵥ M *ᵥ x = 0 := by
    have h := hz (x+y)
    rw [add_comm]
    simpa only [star_add, mulVec_add, add_dotProduct, dotProduct_add, hz x, hz y,
      zero_add, add_zero] using h
  have hboth (x y : Ket A) : star x ⬝ᵥ M *ᵥ y = 0 := by
    have hi := hadd x (Complex.I • y)
    rw [mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def,
      Complex.conj_I, smul_eq_mul, smul_eq_mul] at hi
    have hc : Complex.I * (star x ⬝ᵥ M *ᵥ y - star y ⬝ᵥ M *ᵥ x) = 0 := by
      linear_combination hi
    have he := (mul_eq_zero.mp hc).resolve_left Complex.I_ne_zero
    linear_combination (hadd x y + he) / 2
  ext i j
  have h := hboth (basis i) (basis j)
  rw [mul_basis] at h
  simpa [dotProduct, apply_ite (starRingEnd ℂ), ite_mul] using h

theorem IsIso.gram [DecidableEq A] {U : Op A B} (h : IsIso U) : Uᴴ * U = 1 := by
  apply sub_eq_zero.mp
  apply quadratic_zero
  intro x
  rw [sub_mulVec, ← mulVec_mulVec, one_mulVec, dotProduct_sub, dotProduct_mulVec,
    ← star_mulVec, ← len_sq_complex, ← len_sq_complex, h, sub_self]

theorem Process.TP.gram [DecidableEq A] {F : Process A B} (h : F.TP) :
    (∑ i, (F.K i)ᴴ * F.K i) = 1 := by
  apply sub_eq_zero.mp
  apply quadratic_zero
  intro x
  rw [sub_mulVec, one_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum, ← len_sq_complex x]
  have he (i) : star x ⬝ᵥ (((F.K i)ᴴ * F.K i) *ᵥ x) = (len (F.K i *ᵥ x) : ℂ)^2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, len_sq_complex]
  simp only [he, ← Complex.ofReal_pow, ← Complex.ofReal_sum, h x, sub_self]

theorem parallel_iso [DecidableEq A] [Fintype I] [DecidableEq I] {U : I → Op A B}
    (h : ∀ i, IsIso (U i)) : IsIso (parallel U) :=
  isIso_gram _ (parallel_gram (fun i => (h i).gram))

omit [Fintype A] in
theorem pure_smul (c : ℂ) (y : Ket A) :
    pureState (c • y) = (↑(‖c‖^2) : ℂ) • pureState y := by
  rw [pureState, pureState, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul,
    Complex.star_def, Complex.mul_conj, Complex.sq_norm]

theorem Process.TP.pure_of_branches {F : Process A B} (h : F.TP)
    {x : Ket A} {y : Ket B} (hx : len x = 1) (hy : len y = 1)
    (hb : ∀ i, ∃ c : ℂ, F.K i *ᵥ x = c • y) : F.act (pureState x) = pureState y := by
  choose c hc using hb
  have hw := h x
  simp only [hc, len_smul, hy, hx, mul_one, one_pow] at hw
  simp only [act, pure_evolve, hc, pure_smul, ← sum_smul, ← Complex.ofReal_sum, hw,
    Complex.ofReal_one, one_smul]

end LinearQFT
