import UnitaryQFT.Fourier.Kernel
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Failure probability in the comparison lemma

Count crossings of high-half boundaries by breaking a displacement into
unit steps in whichever direction is shorter. This suffices for the
harmonic bound without evaluating each crossing probability exactly.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset

variable {q : ℕ}

def mismatch (u w : Word q) : ℝ := if high u = high w then 0 else 1

theorem high_lt (even : q/2 + q/2 = q) (u : Word q) : high u < 2^(q/2) := by
  rw [high, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, even]
  exact ZMod.val_lt u

private theorem unit_step (even : q/2 + q/2 = q) (u : Word q) :
    mismatch u (u+1) ≤ (high (u+1):ℝ) - high u +
      (if u = -1 then (2:ℝ)^(q/2) else 0) := by
  have ht := ZMod.val_lt u
  by_cases h : u.val + 1 = 2^q
  · have hu : u = -1 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← ZMod.natCast_zmod_val u, ← Nat.cast_one, ← Nat.cast_add, h]
      exact ZMod.natCast_self _
    rw [if_pos hu]
    have hu' : (high u:ℝ)+1 ≤ 2^(q/2) := by exact_mod_cast high_lt even u
    unfold mismatch
    split <;> linarith [(Nat.cast_nonneg (α := ℝ) (high (u+1)))]
  have he : (u+1).val = u.val+1 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u, ← Nat.cast_one, ← Nat.cast_add,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hle : high u ≤ high (u+1) := by
    unfold high
    rw [he]
    exact Nat.div_le_div_right (by omega)
  have hc : 0 ≤ (if u = -1 then (2:ℝ)^(q/2) else 0) := by split <;> positivity
  apply le_add_of_le_of_nonneg _ hc
  unfold mismatch
  split
  next => exact sub_nonneg.mpr (by exact_mod_cast hle)
  next hn =>
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast (show high u + 1 ≤ high (u+1) by omega)

theorem unit_crossings (even : q/2 + q/2 = q) :
    ∑ u : Word q, mismatch u (u+1) ≤ (2:ℝ)^(q/2) := by
  refine (sum_le_sum (fun u _ => unit_step even u)).trans ?_
  have hsum : (∑ u : Word q, (high (u+1):ℝ)) = ∑ u : Word q, (high u:ℝ) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun u => (high u:ℝ))
  rw [sum_add_distrib, sum_sub_distrib, hsum, sub_self, zero_add]
  simp

/-- A displacement of length d crosses at most dL boundaries, counting
all starting values. -/
theorem forward_crossings (even : q/2 + q/2 = q) (d : ℕ) :
    ∑ u : Word q, mismatch u (u+(d:Word q)) ≤ (d:ℝ) * 2^(q/2) := by
  induction d with
  | zero => simp [mismatch]
  | succ d ih =>
    have step (u : Word q) : mismatch u (u+(d.succ:Word q)) ≤
        mismatch u (u+(d:Word q)) + mismatch (u+(d:Word q)) (u+(d:Word q)+1) := by
      rw [Nat.cast_succ, ← add_assoc]
      unfold mismatch
      split_ifs <;> norm_num1
      all_goals grind
    have hu : (∑ u : Word q, mismatch (u+(d:Word q)) (u+(d:Word q)+1)) =
        ∑ u : Word q, mismatch u (u+1) :=
      Equiv.sum_comp (Equiv.addRight (d:Word q)) (fun u => mismatch u (u+1))
    refine (sum_le_sum (fun u _ => step u)).trans ?_
    rw [sum_add_distrib, hu, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (unit_crossings even)

theorem cyclic_crossings (even : q/2 + q/2 = q) {d : ℕ} (hd : d < 2^q) :
    ∑ u : Word q, mismatch u (u+(d:Word q)) ≤ ((min d (2^q-d):ℕ):ℝ) * 2^(q/2) := by
  rcases min_choice d (2^q-d) with h|h
  · rw [h]; exact forward_crossings even d
  rw [h]
  refine Eq.trans_le ?_ (forward_crossings even (2^q-d))
  have he : (d:Word q) + ((2^q-d:ℕ):Word q) = 0 := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hd.le]
    exact ZMod.natCast_self _
  refine Fintype.sum_equiv (Equiv.addRight (d:Word q)) _ _ fun u => ?_
  change mismatch u (u+(d:Word q)) = mismatch (u+(d:Word q)) (u+(d:Word q)+((2^q-d:ℕ):Word q))
  rw [add_assoc, he, add_zero]
  simp [mismatch, eq_comm]

/-- We dominate the cyclic harmonic sum by the two ordinary harmonic
sums, one in each direction. The term for d=0 is zero by convention. -/
theorem cyclic_harmonic (M : ℕ) :
    (∑ d ∈ range M, 1 / ((min d (M-d):ℕ):ℝ)) ≤ 2 * (1 + Real.log M) := by
  let f (i : ℕ) := 1 / (i:ℝ)
  have he : (∑ i ∈ range M, f (i+1)) ≤ 1 + Real.log M := by
    simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, f, one_div]
      using harmonic_le_one_add_log M
  have ha : (∑ i ∈ range M, f i) ≤ 1 + Real.log M := by
    have hu := sum_range_succ' f M
    rw [sum_range_succ, show f 0 = 0 by simp [f], add_zero] at hu
    exact (le_add_of_nonneg_right (show 0 ≤ f M by unfold f; positivity)).trans (hu.le.trans he)
  have hb : (∑ i ∈ range M, f (M-i)) ≤ 1 + Real.log M := by
    refine le_trans (le_of_eq ?_) he
    rw [← sum_range_reflect (fun i => f (i+1)) M]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show M-1-i+1 = M-i by omega]
  calc
    _ ≤ ∑ d ∈ range M, (f d + f (M-d)) := by
      refine sum_le_sum fun d _ => ?_
      unfold f
      rcases min_choice d (M-d) with h|h
      · rw [h]; exact le_add_of_nonneg_right (by positivity)
      · rw [h]; exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by rw [sum_add_distrib, two_mul]; exact add_le_add ha hb

def failureWeight (z : ℕ) (u w : Word q) :=
  mismatch u w * ‖wordCoupling q z w u‖^2

theorem failure_displacement (even : q/2 + q/2 = q) (b : Word q) {d : ℕ} (hd : d < 2^q) :
    (∑ u : Word q, failureWeight (high b) u (u+d)) ≤
      (1 / ((min d (2^q-d):ℕ):ℝ)) * 2^(q/2) := by
  rcases d.eq_zero_or_pos with h|h
  · simp [h, failureWeight, mismatch]
  let j := min d (2^q-d)
  have hj : 0 < j := lt_min h (by omega)
  have hK : ‖kernel (2^q) ((high b:ℝ)/2^(q/2) - d)‖ ≤ 1 / (j:ℝ) := by
    refine kernel_le h hd (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact_mod_cast (high_lt even b).le
  simp only [failureWeight, transition, ← Finset.sum_mul]
  calc
    _ ≤ ((j:ℝ) * 2^(q/2)) * (1 / (j:ℝ))^2 :=
      mul_le_mul (cyclic_crossings even hd) (pow_le_pow_left₀ (norm_nonneg _) hK 2)
        (by positivity) (by positivity)
    _ = _ := by
      change ((j:ℝ) * 2^(q/2)) * (1 / (j:ℝ))^2 = (1/(j:ℝ)) * 2^(q/2)
      field_simp

theorem failure_sum (even : q/2 + q/2 = q) (b : Word q) :
    (∑ u : Word q, ∑ w, failureWeight (high b) u w) ≤
      2 * (1 + Real.log ((2:ℝ)^q)) * 2^(q/2) := by
  have hu (u : Word q) : (∑ w, failureWeight (high b) u w) =
        ∑ d ∈ range (2^q), failureWeight (high b) u (u+d) := by
    have e : (∑ d : Word q, failureWeight (high b) u (u+d)) =
        ∑ w, failureWeight (high b) u w :=
      Equiv.sum_comp (Equiv.addLeft u) (failureWeight (high b) u)
    exact e.symm.trans (sum_word_range _)
  simp_rw [hu]
  rw [sum_comm]
  refine (sum_le_sum (fun d hd => failure_displacement even b (mem_range.mp hd))).trans ?_
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using cyclic_harmonic (2^q)

/-- The upper bound on the loss from Lemma IV.1. -/
theorem loss_bound (even : q/2 + q/2 = q) :
    loss q ≤ 2 * (1 + Real.log ((2:ℝ)^q)) / 2^(q/2) := by
  have he (u : Pair q) (y : Word q) :
      (if high u.1 = high y then 0 else ‖wordCoupling q (high u.2) y u.1‖^2)
      = failureWeight (high u.2) u.1 y := by
    unfold failureWeight mismatch
    split <;> simp
  unfold loss
  simp_rw [he]
  rw [Fintype.sum_prod_type, sum_comm]
  refine (div_le_div_of_nonneg_right
    (sum_le_sum (fun b _ => failure_sum even b)) (by positivity)).trans ?_
  simp only [sum_const, nsmul_eq_mul, card_univ, Pair, Fintype.card_prod,
    card_word, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h : (2:ℝ)^q = 2^(q/2) * 2^(q/2) := by rw [← pow_add, even]
  rw [h]
  apply le_of_eq
  field_simp

/-- Comparison lemma, with r = 2(k+1) words. -/
theorem two_layer_overlap (q k : ℕ) (even : q/2 + q/2 = q)
    (U : Sq (Pairs q k)) (h : Uᴴ * U = 1) :
    ((U * ordered q k)ᴴ * (U * testedLayers q k)).trace / (2:ℂ)^(q*(2*(k+1))) =
      (1 - (loss q:ℂ))^k ∧
    0 ≤ loss q ∧ loss q ≤ 2 * (1 + Real.log ((2:ℝ)^q)) / 2^(q/2) :=
  ⟨comparison_overlap q k U h, loss_nonneg q, loss_bound even⟩

end UnitaryQFT
