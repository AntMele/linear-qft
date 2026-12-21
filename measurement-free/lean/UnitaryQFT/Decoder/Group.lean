import UnitaryQFT.Decoder.Failure
import UnitaryQFT.Decoder.VoteTrees

/-! Voting on one group and the terminal repetition code. The event
used in each bound depends on the physical errors alone. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset

variable {I : Type} [Fintype I] [DecidableEq I] {t k l : ℕ}

def support (e : I → Bool) := univ.filter fun i => e i = true

theorem Partitions.failure (Q : Partitions I) (mate : Mate I) (sep : Q.Separated mate t)
    (P : I → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48)
    (hk : 0 < k) (ht : k ≤ 2^(2^t)) :
    (independent P).prob (fun e => Q.residual (support e) t ≠ ∅) ≤
      (Fintype.card I : ℝ) / (k:ℝ)^8 := by
  apply group_failure (moves:=Q.moves) (fun u i => Q.moves_le _ i) P hp hk ht
  intro e he
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨S,hS,hc,hs⟩ := Q.residual_tree mate sep hi
  exact ⟨i,S,hS,hc,fun j hj => (mem_filter.mp (hs hj)).2⟩

private theorem repetition_bound (hk : 0 < k) (hl : k ≤ 2^l) :
    (2:ℝ)^(2*l+1) * (1/2^48:ℝ)^(l+1) ≤ 1 / (k:ℝ)^8 := by
  have hc : (k:ℝ) ≤ 2^l := by exact_mod_cast hl
  rw [div_pow,one_pow,mul_one_div,← pow_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) (by positivity)).trans ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem majority_failure (P : I → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48)
    (hk : 0 < k) (hl : k ≤ 2^l) (hi : Fintype.card I = 2*l+1) :
    (independent P).prob (fun e => l+1 ≤ (support e).card) ≤ 1 / (k:ℝ)^8 := by
  let f (S : Finset I) (e : I → Bool) := l+1 ≤ S.card ∧ ∀ i ∈ S, e i = true
  have hb (S : Finset I) : (independent P).prob (f S) ≤ (1/2^48:ℝ)^(l+1) := by
    by_cases h : l+1 ≤ S.card
    · refine (Law.prob_mono _ (fun _ hx => hx.2)).trans ((leaf_probability P hp S).trans ?_)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    · simp [Law.prob,f,h]
  refine (Law.prob_mono _ ?_).trans ((Law.union _ f).trans ((sum_le_sum (fun S _ => hb S)).trans ?_))
  · exact fun e he => ⟨support e,he,fun _ hj => (mem_filter.mp hj).2⟩
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,hi]
  push_cast
  exact repetition_bound hk hl

end UnitaryQFT.Voting
