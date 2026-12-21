import UnitaryQFT.Encoding.Tickets

/-! The Fourier coefficients in a subtraction are real signs times
powers of two. We count the signed multiplicities after taking a common
denominator, retaining the cutoff in the sum of absolute weights. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X Y J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {s t j : ℕ}

theorem weight_sign {q : ℤ} (hq : (2:ℤ)^j ∣ q) (z : Word (j+1)) :
    ∃ b : ℤ, (b : ℂ) = (2:ℂ)^(j+1) * weight q z := by
  obtain ⟨q,rfl⟩ := hq
  let a := (-(↑((2:ℤ)^j*q) : Word (j+1))) * z
  have hz : (2:Word (j+1))^(j+1) = 0 := by
    exact_mod_cast (ZMod.natCast_self (2^(j+1)))
  have ha : a+a = 0 := by
    simp only [a,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    linear_combination -(q : Word (j+1)) * z * hz
  have hb : χ a ^ 2 = 1 ^ 2 := by rw [sq,← χ_add,ha,χ_zero,one_pow]
  rw [weight,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h|h
  · exact ⟨1,by rw [Int.cast_one]; exact h.symm⟩
  · exact ⟨-1,by rw [Int.cast_neg,Int.cast_one]; exact h.symm⟩

omit [Fintype K] [DecidableEq K] in
theorem plane_dvd (E : Matrix K J ℤ) (S : Finset J) (i : K) :
    (2:ℤ)^j ∣ (E *ᵥ plane j S) i := by
  apply Finset.dvd_sum
  intro l _
  apply dvd_mul_of_dvd_right
  by_cases h : l ∈ S <;> simp [plane,h]

omit [Fintype K] in
theorem slice_integer {q : K → ℤ} (hq : ∀ i, (2:ℤ)^j ∣ q i) (S : Finset K)
    (i : K) (z : Word (j+1)) :
    ∃ b : ℤ, (b : ℂ) = (2:ℂ)^(j+1) * slice S q i z := by
  obtain ⟨b,hb⟩ := weight_sign (hq i) z
  by_cases h : i ∈ S
  · refine ⟨(if z = 0 then (2:ℤ)^(j+1) else 0)-b,?_⟩
    by_cases hz : z = 0 <;> simp [Batch.slice,h,mul_sub,hz,Int.cast_sub,hb]
  · simpa only [Batch.slice,if_neg h] using (show ∃ c : ℤ, (c:ℂ) = (2:ℂ)^(j+1)*weight (q i) z from ⟨b,hb⟩)

def volume (s : ℕ) (K : Type) [Fintype K] := (2^s)^Fintype.card K

theorem integer_product {q : K → ℤ} (hq : ∀ i, (2:ℤ)^j ∣ q i) (S : Finset K)
    (z : V K (j+1)) :
    ∃ b : ℤ, (b : ℂ) = volume (j+1) K * ∏ i, slice S q i (z i) := by
  choose b hb using fun i => slice_integer hq S i (z i)
  exact ⟨∏ i,b i,by simp only [Int.cast_prod,hb,prod_mul_distrib,prod_const,
    card_univ,volume,Nat.cast_pow,Nat.cast_ofNat]⟩

def toll (t : ℕ) (K : Type) [Fintype K] :=
  ∑ S ∈ (univ : Finset K).powerset with S.card ≤ t, 2^S.card

theorem test_tickets {q : K → ℤ} (hq : ∀ i, (2:ℤ)^j ∣ q i) (t : ℕ)
    (F : Y → X → ℂ) (p : V K (j+1) → Y) :
    Tickets F (volume (j+1) K * toll t K)
      (fun x => (volume (j+1) K : ℂ) * test (j+1) t q (fun z => F (p z) x)) := by
  simp only [test,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,toll,mul_sum,← mul_assoc]
  apply Tickets.sum
  intro S _
  choose b hb using integer_product hq S
  have hc : ∑ z, (b z).natAbs * 1 ≤ volume (j+1) K * 2^S.card := by
    have hu := mul_le_mul_of_nonneg_left (test_mass (j+1) S q)
      (Nat.cast_nonneg (α := ℝ) (volume (j+1) K))
    rw [mul_sum] at hu
    have hn (z) : ((b z).natAbs : ℝ) =
        volume (j+1) K * ‖∏ i, slice S q i (z i)‖ := by
      simpa [norm_mul] using congrArg norm (hb z)
    simp only [mul_one]
    rw [← Nat.cast_le (α := ℝ),Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    simp_rw [hn]
    exact hu
  refine Tickets.mono ?_ hc
  apply Tickets.sum
  intro z _
  rw [← hb]
  exact (Tickets.atom F (p z)).mulInt (b z)

end UnitaryQFT.Encoding
