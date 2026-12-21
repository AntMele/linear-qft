import UnitaryQFT.Product.DigitWeightBit

/-! The two arrays of independent digit positions give a product of
truncated factors. Summing over the unused suffix cancels the padding. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT Finset
open scoped Real Classical

variable {s k K : ℕ}

theorem digitWeight_eq (z : Digits s k) :
    digitWeight k z =
      (∏ i : Fin k, digitMass (π/4) (z.1 i).val) *
      (∏ i : Fin k, digitMass (1/((i.val+1:ℕ):ℝ)) (z.2 i).val) := by
  rw [digitWeight,← prod_mul_distrib]
  split
  next h =>
    simp only [digitPower,if_pos (Fin.isLt _),← prod_pow_eq_pow_sum,one_div,← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨ha,hb⟩ := h i i.isLt
    rw [reciprocal_eq (by omega),one_div] at hb
    rw [digitMass,digitMass,if_pos ha,if_pos hb,
      show (z.1 i).val + (z.2 i).val + 2 =
        ((z.1 i).val+1) + ((z.2 i).val+1) by omega,pow_add _ (_+1),div_mul_div_comm,one_mul,one_div]
  next h =>
    unfold digitPass at h
    push_neg at h
    obtain ⟨i,_,hi⟩ := h
    symm
    refine prod_eq_zero (mem_univ i) ?_
    by_cases ha : digitBit (π/4) (z.1 i).val = true
    · have hb := hi ha
      rw [reciprocal_eq (by omega)] at hb
      simp only [digitMass,if_neg hb,mul_zero]
    · simp [digitMass,ha]

theorem digit_product (s k : ℕ) :
    (∑ z : Digits s k, digitWeight k z) =
      ∏ i : Fin k, digitTotal (logSize s+6) (π/4) *
        digitTotal (logSize s+6) (1/((i.val+1:ℕ):ℝ)) := by
  simp_rw [digitWeight_eq]
  rw [Fintype.sum_prod_type,prod_mul_distrib]
  simp only [digitTotal,Fintype.prod_sum,← mul_sum,← sum_mul]

theorem digit_restrict (hk : k ≤ K) (z : Digits s K) :
    digitWeight k z =
      digitWeight k ((z.1 ∘ Fin.castLE hk,z.2 ∘ Fin.castLE hk) : Digits s k) := by
  let r : Digits s k := (z.1 ∘ Fin.castLE hk,z.2 ∘ Fin.castLE hk)
  have he : digitPower k r = digitPower k z := by
    unfold digitPower
    apply Fintype.sum_of_injective (Fin.castLE hk) (Fin.castLE_injective hk)
    · intro i hi
      rw [if_neg (fun h => hi ⟨⟨_,h⟩,rfl⟩)]
    · intro i
      rfl
  have hp : digitPass k z ↔ digitPass k r := by
    constructor
    · intro h i hi
      exact h (Fin.castLE hk i) hi
    · intro h i hi
      exact h ⟨i.val,hi⟩ hi
  change _ = digitWeight k r
  simp only [digitWeight,hp,he]

theorem digit_padded (hk : k ≤ K) :
    (∑ z : Digits s K, digitWeight k z * 2^(2*k*(logSize s+6))) /
        (Fintype.card (Digits s K):ℝ) = ∑ z : Digits s k, digitWeight k z := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  let e : (Digits s k × Digits s a) ≃ Digits s (k+a) :=
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Fin.appendEquiv k a) (Fin.appendEquiv k a))
  have hr (x : Digits s k) (y : Digits s a) : digitWeight k (e (x,y)) = digitWeight k x := by
    rw [digit_restrict hk]
    congr 1
    apply Prod.ext
    · funext i
      exact Fin.append_left x.1 y.1 i
    · funext i
      exact Fin.append_left x.2 y.2 i
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [hr,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul]
  have hw : Fintype.card (Word (logSize s+6)) = 2^(logSize s+6) := ZMod.card _
  simp only [Digits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hw,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_add _ k a,show 2*k*(logSize s+6) = (logSize s+6)*k*2 by ring,pow_mul,pow_mul]
  field_simp

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
