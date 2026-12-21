import UnitaryQFT.Subword.Recovery

/-!
The common decoding event of Appendix F at the level of finite probability.
This file uses a nearest-codeword rule. It proves the order of quantifiers,
including simultaneous success for all messages under nonidentical noise.
It makes no claim about the gate count of the decoder.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset
open scoped Classical

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def distance (x y : I → Bool) := (univ.filter fun i => x i ≠ y i).card

/-- A monotone function of the number of matches. -/
def score (x y : I → Bool) : ℝ := ∏ i, if x i = y i then (4:ℝ) else 1

omit [DecidableEq I] in
theorem score_pos (x y : I → Bool) : 0 < score x y :=
  prod_pos fun _ _ => by split <;> norm_num

omit [DecidableEq I] in
private theorem best (encode : Bits k → I → Bool) (y : I → Bool) :
    ∃ x, ∀ z, score (encode z) y ≤ score (encode x) y := by
  obtain ⟨x, _, h⟩ := exists_max_image univ (fun z => score (encode z) y) univ_nonempty
  exact ⟨x, fun z => h z (mem_univ _)⟩

def decoder (encode : Bits k → I → Bool) (y : I → Bool) := (best encode y).choose

private def ratio (u v e : Bool) : ℝ :=
  if u = v then 1 else if e then 4 else 1/4

private theorem ratio_pos (u v e : Bool) : 0 < ratio u v e := by
  unfold ratio
  split_ifs <;> norm_num

private theorem ratio_mean (P : Law Bool) (hp : P.mass true ≤ 1/2^48) (u v : Bool) :
    P.expect (ratio u v) ≤ if u = v then 1 else 1/2 := by
  have ht := P.total
  rw [Fintype.sum_bool] at ht
  rw [Law.expect, Fintype.sum_bool]
  by_cases h : u = v <;> simp [ratio, h] <;> linarith

omit [DecidableEq I] in
private theorem score_ratio (x y e : I → Bool) :
    score y (fun i => x i ^^ e i) =
      score x (fun i => x i ^^ e i) * ∏ i, ratio (x i) (y i) (e i) := by
  rw [score, score, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> cases e i <;> norm_num [ratio]

theorem factor_mean (P : I → Law Bool) (f : I → Bool → ℝ) :
    (independent P).expect (fun e => ∏ i, f i (e i)) = ∏ i, (P i).expect (f i) := by
  simp only [Law.expect, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => (P i).mass b * f i b)).symm

/-- A competing codeword must beat the true codeword on their
disagreement set. The likelihood ratio has small expectation there. -/
theorem competing (P : I → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48)
    (x y : I → Bool) :
    (independent P).prob (fun e =>
      score x (fun i => x i ^^ e i) ≤ score y (fun i => x i ^^ e i)) ≤
      (1/2:ℝ) ^ distance x y := by
  let f (i : I) := ratio (x i) (y i)
  calc
    _ ≤ (independent P).expect (fun e => ∏ i, f i (e i)) := by
      unfold Law.prob Law.expect
      refine sum_le_sum fun e _ => ?_
      split
      next h =>
        rw [score_ratio x y e] at h
        have h₁ := (le_mul_iff_one_le_right (score_pos _ _)).mp h
        exact le_mul_of_one_le_right (Law.nonneg _ _) h₁
      next =>
        exact mul_nonneg (Law.nonneg _ _) (prod_nonneg fun _ _ => (ratio_pos _ _ _).le)
    _ = ∏ i, (P i).expect (f i) := factor_mean P f
    _ ≤ ∏ i, if x i = y i then 1 else (1/2:ℝ) :=
      prod_le_prod
        (fun i _ => sum_nonneg fun b _ => mul_nonneg ((P i).nonneg b) (ratio_pos _ _ _).le)
        (fun i _ => ratio_mean _ (hp i) _ _)
    _ = _ := by
      rw [distance, ← prod_const, prod_filter]
      simp only [ne_eq, ite_not]

/-- Shortening or enlarging the alphabet of the coordinates is unnecessary.
A distance of 7k allows a union bound over all pairs of k-bit messages. -/
theorem common_event (hk : 0 < k) (encode : Bits k → I → Bool)
    (hd : ∀ x y, x ≠ y → 7*k ≤ distance (encode x) (encode y))
    (P : I → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48) :
    (independent P).prob (commonFailure encode (decoder encode)) ≤ 1/(k:ℝ)^5 := by
  let bad (z : Bits k × Bits k) (e : I → Bool) :=
    z.1 ≠ z.2 ∧ score (encode z.1) (fun i => encode z.1 i ^^ e i) ≤
      score (encode z.2) (fun i => encode z.1 i ^^ e i)
  have he (z : Bits k × Bits k) :
      (independent P).prob (bad z) ≤ (1/2:ℝ) ^ (7*k) := by
    by_cases h : z.1 = z.2
    · simp [Law.prob, bad, h]
    refine le_trans (Law.prob_mono _ (fun _ hz => hz.2)) ?_
    exact (competing P hp _ _).trans (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (hd _ _ h))
  refine le_trans (Law.prob_mono _ ?_) ((Law.union _ bad).trans
    ((sum_le_sum (fun z _ => he z)).trans ?_))
  · rintro e ⟨x,hx⟩
    exact ⟨(x, _), Ne.symm hx, (best encode _).choose_spec x⟩
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod]
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  push_cast
  rw [one_div, inv_pow, Nat.mul_comm 7 k, pow_mul]
  calc
    _ = 1 / ((2:ℝ)^k)^5 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h _)

end UnitaryQFT.Seed
