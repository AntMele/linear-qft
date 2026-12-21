import UnitaryQFT.Decoder.Count

/-! The probability of a surviving error in one group. We count
only trees with distinct leaves, since independence gives one
factor of the error probability per distinct input position. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset

variable {I : Type} [Fintype I] [DecidableEq I] {t k : ℕ} {moves : ℕ → I → Finset I}

def leaves (moves : ℕ → I → Finset I) (t : ℕ) (i : I) :=
  (witnesses moves t i).filter fun S => S.card = 2^t

private theorem scale_bound (hk : 0 < k) (ht : k ≤ 2^(2^t)) :
    (2:ℝ)^(40*2^t) * (1/2^48:ℝ)^(2^t) ≤ 1 / (k:ℝ)^8 := by
  have hc : (k:ℝ) ≤ 2^(2^t) := by exact_mod_cast ht
  calc
    _ = 1 / ((2:ℝ)^(2^t))^8 := by
      rw [mul_comm 40,pow_mul,div_pow,one_pow,← pow_mul (2:ℝ) 48,mul_comm 48,pow_mul (2:ℝ) (2^t) 48]
      field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hc _)

def rooted (moves : ℕ → I → Finset I) (t : ℕ) (i : I) (e : I → Bool) :=
  ∃ S : ↥(leaves moves t i), ∀ j ∈ S.val, e j = true

theorem root_failure (h : ∀ u i, (moves (u+1) i).card ≤ 2^(4+8*(u+1)))
    (P : I → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48)
    (hk : 0 < k) (ht : k ≤ 2^(2^t)) (i : I) :
    (independent P).prob (rooted moves t i) ≤ 1 / (k:ℝ)^8 := by
  classical
  let f (S : ↥(leaves moves t i)) (e : I → Bool) := ∀ j ∈ S.val, e j = true
  have hb (S : ↥(leaves moves t i)) :
      (independent P).prob (f S) ≤ (1/2^48:ℝ)^(2^t) := by
    have hc : S.val.card = 2^t := (mem_filter.mp S.property).2
    simpa only [hc] using leaf_probability P hp S.val
  have hn : (leaves moves t i).card ≤ 2^(40*2^t) :=
    (card_filter_le _ _).trans ((witness_count h t i).trans
      (Nat.pow_le_pow_right (by decide) (by have := bits_exact t; omega)))
  refine (Law.union _ f).trans ((sum_le_sum (fun S _ => hb S)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : ((leaves moves t i).card : ℝ)
    ≤ 2^(40*2^t)) (by positivity)).trans (scale_bound hk ht)

/-- This can also bound the event that the decoder fails for any message,
provided failure implies the existence of a tree of flipped bits. -/
theorem group_failure (h : ∀ u i, (moves (u+1) i).card ≤ 2^(4+8*(u+1)))
    (P : I → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48)
    (hk : 0 < k) (ht : k ≤ 2^(2^t)) (fail : (I → Bool) → Prop)
    (cert : ∀ e, fail e → ∃ i, ∃ S ∈ witnesses moves t i, S.card = 2^t ∧
      ∀ j ∈ S, e j = true) :
    (independent P).prob fail ≤ (Fintype.card I : ℝ) / (k:ℝ)^8 := by
  refine (Law.prob_mono _ ?_).trans ((Law.union _ (rooted moves t)).trans
    ((sum_le_sum (fun i _ => root_failure h P hp hk ht i)).trans ?_))
  · intro e he
    obtain ⟨i,S,hS,hc,hw⟩ := cert e he
    exact ⟨i,⟨S,mem_filter.mpr ⟨hS,hc⟩⟩,hw⟩
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div]

end UnitaryQFT.Voting
