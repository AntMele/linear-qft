import LinearQFT.Fourier.Digits

/-!
Appendix B. Counting changes under addition of a power of two. Splitting into
odd and even inputs includes the wraparound case, including an all-ones word.
The first and second moments follow by finite induction.
-/

noncomputable section
namespace LinearQFT.Resource
open Finset

def differences (p x y : ℕ) :=
  ∑ i ∈ range p, if x.testBit i = y.testBit i then 0 else 1

variable {p : ℕ}

def changed (s : ℕ) (x : Word p) : ℕ := differences p x.val (x.val + 2^s)

theorem differences_mod (p x y : ℕ) :
    differences p x (y % 2^p) = differences p x y := by
  apply sum_congr rfl
  intro i hi
  simp [Nat.testBit_mod_two_pow, mem_range.mp hi]

theorem differences_step (p x y : ℕ) :
    differences (p+1) x y = differences p (x/2) (y/2) +
      (if x.testBit 0 = y.testBit 0 then 0 else 1) := by
  rw [differences, sum_range_succ']
  simp only [Nat.testBit_succ, differences]

theorem changed_mod (s : ℕ) (x : Word p) :
    differences p x.val (x+2^s).val = changed s x := by
  have he : x+2^s = (↑(x.val+2^s : ℕ) : Word p) := by simp
  rw [he, ZMod.val_natCast, differences_mod]
  rfl

def parityWord : Bool ≃ Word 1 :=
  Equiv.ofBijective (fun i => if i then 1 else 0) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    intro i j
    cases i <;> cases j <;> decide

def pushBit (x : Word p) (e : Bool) : Word (p+1) :=
  joinWord x (parityWord e)

theorem push_val (x : Word p) (e : Bool) :
    (pushBit x e).val = 2*x.val + (if e then 1 else 0) := by
  rw [pushBit, join_val, Nat.mul_comm]
  change 2*x.val + (parityWord e).val = _
  cases e
  · rw [show parityWord false = (0 : Word 1) by rfl, ZMod.val_zero]
    rfl
  · rw [show parityWord true = (1 : Word 1) by rfl, ZMod.val_one_eq_one_mod]
    rfl

theorem sum_parity {M : Type} [AddCommMonoid M] (f : Word (p+1) → M) :
    ∑ y, f y = ∑ x : Word p, (f (pushBit x true) + f (pushBit x false)) := by
  let e := (Equiv.prodCongr (Equiv.refl (Word p)) parityWord).trans (joinEquiv p 1)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

theorem changed_even (x : Word p) : changed 0 (pushBit x false) = 1 := by
  rw [changed, push_val, differences_step]
  simp [Nat.testBit_zero, Nat.mul_add_div, differences]

theorem changed_odd (x : Word p) : changed 0 (pushBit x true) = changed 0 x + 1 := by
  rw [changed, push_val, differences_step]
  have h : (2*x.val + 1 + 1) / 2 = x.val + 1 := by omega
  have hm : (2*x.val + 1 + 1) % 2 = 0 := by omega
  simp [Nat.testBit_zero, h, hm, Nat.mul_add_div, changed]

theorem changed_succ (s : ℕ) (x : Word p) (e : Bool) :
    changed (s+1) (pushBit x e) = changed s x := by
  rw [changed, push_val, differences_step, pow_succ]
  let a := if e then 1 else 0
  have ha : a < 2 := by unfold a; split <;> decide
  have h1 : (2*x.val + a) / 2 = x.val := by omega
  have h2 : (2*x.val + a + 2^s*2) / 2 = x.val + 2^s := by omega
  have hm : (2*x.val + a + 2^s*2) % 2 = (2*x.val + a) % 2 := by omega
  change differences p ((2*x.val+a)/2) ((2*x.val+a+2^s*2)/2) +
    (if (2*x.val+a).testBit 0 = (2*x.val+a+2^s*2).testBit 0 then 0 else 1) = _
  rw [h1, h2, Nat.testBit_zero, Nat.testBit_zero, hm, if_pos rfl, add_zero]
  rfl

/-- This bound does not require the shift to be smaller than 2^p. -/
theorem moments (p s : ℕ) :
    (∑ x : Word p, (changed s x : ℝ)) ≤ 2 * 2^p ∧
    (∑ x : Word p, (changed s x : ℝ)^2) ≤ 6 * 2^p := by
  induction p generalizing s with
  | zero => simp [changed, differences]
  | succ p ih =>
    rw [sum_parity, sum_parity, pow_succ]
    cases s with
    | zero =>
      have he (x : Word p) : ((changed 0 x:ℝ)+1)^2 + 1^2 =
          (changed 0 x:ℝ)^2 + 2*(changed 0 x:ℝ) + 2 := by ring
      simp only [changed_odd, changed_even, Nat.cast_add, Nat.cast_one, he, sum_add_distrib,
        ← mul_sum, sum_const, card_univ, card_word, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      constructor <;> linarith [(ih 0).1, (ih 0).2]
    | succ s =>
      simp only [changed_succ, sum_add_distrib]
      constructor <;> linarith [(ih s).1, (ih s).2]

end LinearQFT.Resource

namespace LinearQFT.Resource
open Finset

/-- Exact tail count, with ℓ = k+1. Dividing by 2^p gives 2^(−k) up to
the last possible carry. -/
theorem carry_tail (p s k : ℕ) :
    (∑ x : Word p, if k < changed s x then (1:ℕ) else 0) =
      if s+k < p then 2^(p-k) else 0 := by
  induction p generalizing s k with
  | zero => simp [changed, differences]
  | succ p ih =>
    rw [sum_parity]
    cases s with
    | zero =>
      cases k with
      | zero => simp [changed_odd, changed_even, pow_succ]
      | succ k =>
        simp only [changed_odd, changed_even, Nat.succ_lt_succ_iff, Nat.not_lt_zero,
          if_false, add_zero, ih, zero_add, Nat.succ_sub_succ_eq_sub]
    | succ s =>
      simp only [changed_succ, sum_add_distrib, ih, Nat.succ_add, Nat.succ_lt_succ_iff]
      by_cases h : s+k < p
      · rw [if_pos h, if_pos h, show p+1-k = p-k+1 by omega, pow_succ, mul_two]
      · simp [h]

theorem changed_bound {p : ℕ} (x : Word p) (s : ℕ) : changed s x ≤ p-s := by
  by_contra! h
  have he := carry_tail p s (p-s)
  rw [if_neg (by omega : ¬s+(p-s) < p)] at he
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he x (mem_univ _)
  rw [if_pos h] at hx
  contradiction

end LinearQFT.Resource
