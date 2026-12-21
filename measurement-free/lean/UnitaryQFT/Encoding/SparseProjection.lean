import UnitaryQFT.Encoding.SparseSigns

/-! Exact signed expansion of a subtraction. The sign of a Fourier
factor at level j is read from the low bit of its unscaled product. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {K : Type} [Fintype K] [DecidableEq K] {k j : ℕ}

theorem bit_phase (u : Word (j+1)) :
    χ (u * 2^j) = if u.val % 2 = 0 then 1 else (-1:ℂ) := by
  have he := χ_high_bit u 0 (Nat.zero_lt_succ j)
  simp only [zero_add,Nat.add_sub_cancel,pow_one] at he
  rw [he]
  split_ifs with h
  · rw [h]
    simp
  · rw [show u.val % 2 = 1 by omega]
    have hu := χ_nat 1 1
    rw [Nat.cast_one, minus_one] at hu
    simpa using hu.symm

theorem factor_sign (c : ℤ) (z : Word (j+1)) :
    factor ((2:ℤ)^j*c) z =
      if ((-(c : Word (j+1))) * z).val % 2 = 0 then 1 else (-1:ℂ) := by
  rw [factor,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    show -(2^j*(c:Word (j+1)))*z = (-c:Word (j+1))*z*2^j by ring,bit_phase]

def signedTerm (q : K → ℤ) (S I : Finset K) (u : V K k) :=
  (-1:ℂ)^(1+(S \ I).card) * ∏ i, factor (q i) (forceZero I u i)

theorem sign_unit {q : K → ℤ} (hq : ∀ i, (2:ℤ)^j ∣ q i) (S I : Finset K)
    (u : V K (j+1)) : ∃ b, signedTerm q S I u = sign b := by
  choose c hc using hq
  have hs : signedTerm q S I u ^ 2 = 1^2 := by
    rw [signedTerm,mul_pow,← prod_pow,← pow_mul,Nat.mul_comm,pow_mul]
    have hh (i : K) : factor (q i) (forceZero I u i)^2 = 1 := by
      rw [hc i,factor_sign]
      split_ifs <;> norm_num
    simp [hh]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem subtraction_terms (t : ℕ) (q : K → ℤ) (F : V K k → ℂ) :
    -(test k t q F) =
      ∑ S ∈ (univ : Finset K).powerset with S.card ≤ t,
        ∑ I ∈ S.powerset, (∑ u : V K k, signedTerm q S I u * F (forceZero I u)) / volume k K := by
  simp only [test,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,slice_decomposition,sum_mul,← sum_neg_distrib]
  apply sum_congr rfl
  intro S _
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_neg_distrib]
  simp only [signedTerm,pow_add,pow_one,mul_assoc,← mul_sum,kernel_mean]
  ring

end UnitaryQFT.Encoding.Sparse
