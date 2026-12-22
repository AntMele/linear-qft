import HexagonV2.Checks.Reliability

/-!
# Exponential accuracy from inverse-polynomial word tests

If a test makes an error with probability at most 2^(-ℓ), comparison
of K words has error at most 2^(-⌊ℓK/C⌋) for a fixed C and all ℓ ≥ C.
The bound is uniform over the word width and both labels.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

private theorem rate_arithmetic (k a b t ℓ C : ℕ) {d : ℝ} (hd : 0 < d)
    (ht : d*k ≤ (t:ℝ)+1) (ha : a ≤ b*k) (hC : 2*((b:ℝ)+1) ≤ C*d) (hl : C ≤ ℓ) :
    ℓ*k / C + a ≤ ℓ*(t+1) := by
  let r := ℓ*k / C
  have hc : 0 < (C:ℝ) := pos_of_mul_pos_left (by linarith : 0 < C*d) hd.le
  have hr : (r:ℝ)*C ≤ (ℓ:ℝ)*k := by exact_mod_cast Nat.div_mul_le_self (ℓ*k) C
  have hL : 2*(b:ℝ) ≤ (ℓ:ℝ)*d :=
    le_trans (by linarith : 2*(b:ℝ) ≤ C*d)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hd.le)
  have he : 2*(r:ℝ) ≤ (ℓ:ℝ)*((t:ℝ)+1) := by
    apply le_of_mul_le_mul_right _ hc
    calc
      _ ≤ ((ℓ:ℝ)*k)*2 := by linarith
      _ ≤ ((ℓ:ℝ)*k)*(C*d) := by gcongr; linarith
      _ = (ℓ:ℝ)*(d*k)*C := by ring
      _ ≤ _ := by gcongr
  have hn : 2*(a:ℝ) ≤ (ℓ:ℝ)*((t:ℝ)+1) := by
    calc
      _ ≤ 2*((b:ℝ)*k) := by gcongr; exact_mod_cast ha
      _ = 2*(b:ℝ)*k := by ring
      _ ≤ (ℓ:ℝ)*d*k := by gcongr
      _ = (ℓ:ℝ)*(d*k) := mul_assoc _ _ _
      _ ≤ _ := by gcongr
  change r + a ≤ _
  exact_mod_cast (show (r:ℝ)+a ≤ (ℓ:ℝ)*((t:ℝ)+1) by linarith)

theorem exponential_checks :
    ∃ C : ℕ, 0 < C ∧ ∀ (I : Type) [Fintype I] [Nonempty I],
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (E : Matrix J I ℤ) (t : ℕ),
      Fintype.card J ≤ C * Fintype.card I ∧
      Batch.Both E (C * Fintype.card I) ∧ ∀ s ℓ : ℕ, C ≤ ℓ →
      ∀ (x y : I → Word s) (p : J → ℝ), (∀ j, p j ∈ Set.Icc (0:ℝ) 1) →
      (∀ j b, b ≠ truth (encode E x) (encode E y) j → probability (p j) b ≤ 1 / 2^ℓ) →
      |threshold t p - (if x = y then 1 else 0)| ≤ 1 / 2^(ℓ*Fintype.card I / C) := by
  classical
  obtain ⟨d,b,hd,h⟩ := codes
  obtain ⟨c,hc⟩ := exists_nat_gt (2*((b:ℝ)+1)/d)
  let C := c+b+1
  have hb : b ≤ C := by unfold C; omega
  have hC : 2*((b:ℝ)+1) ≤ (C:ℝ)*d := by
    exact (le_of_lt ((div_lt_iff₀ hd).mp hc)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show c ≤ C by unfold C; omega)) hd.le)
  refine ⟨C,Nat.succ_pos _,?_⟩
  intro I _ _
  obtain ⟨J,f,E,t,hn,hb',ht,he⟩ := h I
  refine ⟨J,f,Classical.typeDecidableEq J,E,t,hn.trans (Nat.mul_le_mul_right _ hb),
    hb'.mono (Nat.mul_le_mul_right _ hb),?_⟩
  intro s ℓ hl x y p hp hw
  have hi : (1:ℝ)/2^ℓ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans_eq (by simp)⟩
  exact (reliability (he s) x y hp hi hw).trans
    (error_rate hi.1 le_rfl (rate_arithmetic _ _ _ _ _ _ hd ht hn hC hl))

end HexagonV2.Checks
