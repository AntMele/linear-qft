import UnitaryQFT.Product.RecursiveTrial

/-! A finite-table large-deviation bound for the binary port columns. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Port
open Finset
open scoped Classical
variable {M K : ℕ} {P C : Type} [Fintype P] [Fintype C]

def project (t : C → ZMod M) (b : C → Bool) :=
  ∑ c, if b c then t c else 0

def penalty (K : ℕ) (t : C → ZMod M) (b : C → Bool) : ℝ :=
  if M < K*mag (project t b) then 5/8 else 5/4

def flip (c : C) : Equiv.Perm (C → Bool) where
  toFun b i := if i = c then !(b i) else b i
  invFun b i := if i = c then !(b i) else b i
  left_inv b := by funext i; by_cases h : i=c <;> simp [h]
  right_inv b := by funext i; by_cases h : i=c <;> simp [h]

theorem flip_diff (t : C → ZMod M) (b : C → Bool) (c : C) :
    mag (project t b - project t (flip c b)) = mag (t c) := by
  rw [project,project,← sum_sub_distrib,sum_eq_single c]
  · cases h : b c <;> simp [flip,h]
  · intro j _ hj
    simp [flip,hj]
  · simp

theorem pair_bound (t : C → ZMod M) (b : C → Bool) (c : C)
    (h : 2*M < K*mag (t c)) :
    penalty K t b + penalty K t (flip c b) ≤ 2*(15/16 : ℝ) := by
  have he := mag_add (project t b) (-project t (flip c b))
  rw [← sub_eq_add_neg,flip_diff,mag_neg] at he
  have hm := Nat.mul_le_mul_left K he
  rw [mul_add] at hm
  unfold penalty
  split_ifs <;> norm_num
  omega

theorem column_bound [DecidableEq C] (t : C → ZMod M) (h : ∃ c, 2*M < K*mag (t c)) :
    (∑ b, penalty K t b) ≤ (15/16)*Fintype.card (C → Bool) := by
  obtain ⟨c,hc⟩ := h
  have hu := sum_le_sum (s := univ) (fun b _ => pair_bound t b c hc)
  rw [sum_add_distrib,Equiv.sum_comp (flip c),sum_const,card_univ,nsmul_eq_mul] at hu
  linarith

def cost (S : Finset P) (K : ℕ) (t : C → ZMod M) (A : P → C → Bool) : ℝ :=
  ∏ i ∈ S, penalty K t (A i)

omit [Fintype P] in
theorem cost_pos (S : Finset P) (K : ℕ) (t : C → ZMod M) (A : P → C → Bool) :
    0 ≤ cost S K t A := by
  exact prod_nonneg fun i _ => by unfold penalty; split <;> norm_num

omit [Fintype P] in
theorem many (S : Finset P) (K : ℕ) (t : C → ZMod M) (A : P → C → Bool)
    (h : cost S K t A < 1) : S.card ≤
      4*(S.filter fun i => M < K*mag (project t (A i))).card := by
  let U := S.filter fun i => M < K*mag (project t (A i))
  have he : cost S K t A = (5/4:ℝ)^S.card / 2^U.card := by
    unfold cost
    have hu : ∀ i, penalty K t (A i) =
        (5/4:ℝ) / (if M < K*mag (project t (A i)) then 2 else 1) := by
      intro i
      unfold penalty
      split <;> norm_num
    rw [div_pow]
    simp_rw [hu,prod_div_distrib,← prod_filter,prod_const,U]
  rw [he,div_lt_iff₀ (by positivity),one_mul] at h
  by_contra! hn
  have hh : (2:ℝ)^U.card ≤ (5/4:ℝ)^S.card := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) hn.le)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact h.not_ge hh

theorem cost_sum [DecidableEq C] [DecidableEq P] (S : Finset P) (t : C → ZMod M) (h : ∃ c, 2*M < K*mag (t c)) :
    (∑ A, cost S K t A) ≤ (15/16:ℝ)^S.card*Fintype.card (P → C → Bool) := by
  let f := fun (i : P) (b : C → Bool) => if i ∈ S then penalty K t b else 1
  have he (A : P → C → Bool) : cost S K t A = ∏ i, f i (A i) := by
    simp [cost,f]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  have hi (i : P) : (∑ b, f i b) ≤
      (if i ∈ S then 15/16 else 1) * (Fintype.card (C → Bool):ℝ) := by
    by_cases h' : i ∈ S
    · simpa only [f,h',ite_true] using column_bound t h
    · simp [f,h']
  apply (Finset.prod_le_prod (fun i _ => sum_nonneg (fun b _ => by
    unfold f penalty
    split_ifs <;> norm_num)) (fun i _ => hi i)).trans
  rw [prod_mul_distrib]
  simp [div_pow]

end UnitaryQFT.Product.Cyclic.Port
