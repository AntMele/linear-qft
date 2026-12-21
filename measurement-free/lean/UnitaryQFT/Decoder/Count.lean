import UnitaryQFT.Decoder.Trees

/-! Count the possible certificates before taking the probability
over the independent errors. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset

variable {I : Type} [DecidableEq I] {t : ℕ} {moves : ℕ → I → Finset I}

def treeBits : ℕ → ℕ
  | 0 => 0
  | u+1 => 2 * (4 + 8*(u+1) + treeBits u)

theorem bits_exact (t : ℕ) : treeBits t + 16*t + 40 = 40 * 2^t := by
  induction t with
  | zero => simp [treeBits]
  | succ t ih => rw [treeBits,pow_succ]; omega

private theorem union_count {A B : Type} [DecidableEq B] {s : Finset A}
    {f : A → Finset B} {m n : ℕ} (h : s.card ≤ m) (hf : ∀ i, (f i).card ≤ n) :
    (s.biUnion f).card ≤ m*n := by
  exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun i _ => hf i)).trans
    (by simpa using Nat.mul_le_mul_right n h))

theorem witness_count (h : ∀ u i, (moves (u+1) i).card ≤ 2^(4+8*(u+1))) (t : ℕ) (i : I) :
    (witnesses moves t i).card ≤ 2^(treeBits t) := by
  induction t generalizing i with
  | zero => simp [witnesses,treeBits]
  | succ u ih =>
    rw [witnesses,treeBits,show 2*(4+8*(u+1)+treeBits u) =
      (4+8*(u+1))+((4+8*(u+1))+(treeBits u+treeBits u)) by omega,
      pow_add,pow_add _ (4+8*(u+1)),pow_add _ (treeBits u)]
    exact union_count (h u i) fun l => union_count (h u i) fun r =>
      union_count (ih l) fun _ => card_image_le.trans (ih r)

variable [Fintype I]

theorem leaf_probability (P : I → Law Bool) (hp : ∀ i, (P i).mass true ≤ 1/2^48)
    (S : Finset I) :
    (independent P).prob (fun e => ∀ i ∈ S, e i = true) ≤ (1/2^48:ℝ)^S.card := by
  classical
  let f (i : I) (b : Bool) : ℝ := if i ∈ S then if b then 1 else 0 else 1
  have hf (i : I) (b : Bool) : 0 ≤ f i b := by unfold f; split_ifs <;> norm_num
  have he (i : I) : (P i).expect (f i) ≤ if i ∈ S then 1/2^48 else 1 := by
    by_cases h : i ∈ S
    · simpa [f,h,Law.expect,Fintype.sum_bool] using hp i
    · simpa [f,h,Law.expect] using (P i).total.le
  calc
    _ ≤ (independent P).expect (fun e => ∏ i, f i (e i)) := by
      unfold Law.prob Law.expect
      refine sum_le_sum fun e _ => ?_
      split
      next h =>
        have hv : ∏ i, f i (e i) = 1 := by
          refine prod_eq_one fun i _ => ?_
          by_cases hi : i ∈ S
          · simp [f,hi,h i hi]
          · simp [f,hi]
        exact le_mul_of_one_le_right (Law.nonneg _ _) hv.ge
      next => exact mul_nonneg (Law.nonneg _ _) (prod_nonneg fun _ _ => hf _ _)
    _ = ∏ i, (P i).expect (f i) := Seed.factor_mean P f
    _ ≤ ∏ i, if i ∈ S then (1/2^48:ℝ) else 1 :=
      prod_le_prod (fun i _ => sum_nonneg fun b _ =>
        mul_nonneg ((P i).nonneg b) (hf i b)) (fun i _ => he i)
    _ = _ := by rw [← prod_filter]; simp

end UnitaryQFT.Voting
