import LinearQFT.Fourier.Bits

/-!
Binary expansions, phase gradients and the embedding of a coarser phase
grid into a finer one. These identities are also used in the carry decoder.
-/

noncomputable section
namespace LinearQFT
open Finset

def digit (x k : ℕ) := x / 2^k % 2

theorem digit_lt (x k : ℕ) : digit x k < 2 := Nat.mod_lt _ (by decide)
theorem digit_cases (x k : ℕ) : digit x k = 0 ∨ digit x k = 1 := by
  have := digit_lt x k
  omega

theorem digit_if (x k : ℕ) : digit x k = if x.testBit k then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change digit x k = if decide (digit x k = 1) then 1 else 0
  rcases digit_cases x k with h | h <;> simp [h]

theorem mod_digit (x k : ℕ) :
    x % 2^(k+1) = x % 2^k + 2^k * digit x k := Nat.mod_pow_succ

theorem binary_prefix (x k : ℕ) :
    ∑ i ∈ range k, 2^i * digit x i = x % 2^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [sum_range_succ, ih, mod_digit]

variable {p a d : ℕ}

theorem binary_word (x : Word p) :
    ∑ i : Fin p, 2^i.val * digit x.val i.val = x.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^i * digit x.val i), binary_prefix,
    Nat.mod_eq_of_lt (ZMod.val_lt x)]

theorem word_expansion (x : Word p) :
    ∑ i : Fin p, (if bit x i then (2:Word p)^i.val else 0) = x := by
  have he := congrArg (Nat.cast : ℕ → Word p) (binary_word x)
  push_cast at he
  rw [ZMod.natCast_zmod_val] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun i _ => ?_
  rw [digit_if, bit]
  split <;> simp

theorem χ_sum {I : Type} (s : Finset I) (f : I → Word p) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, χ_add, ih]

/-- The factor on wire i depends only on the classical parameter z and i. -/
theorem gradient (z : Word p) (x : Word a) :
    χ (z * (x.val : Word p)) =
      ∏ i : Fin a, if bit x i then χ (z * 2^i.val) else 1 := by
  rw [← binary_word x, Nat.cast_sum, Finset.mul_sum, χ_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [digit_if, bit]
  split <;> simp

/-- Shift the bit positions of the addend. -/
def scaled (p d x : ℕ) : Word p := (2:Word p)^(p-d) * (x:Word p)

theorem χ_scaled (h : d ≤ p) (x : ℕ) :
    χ (scaled p d x) = χ (x : Word d) := by
  rw [scaled, ← Nat.cast_ofNat (R := Word p) (n := 2), ← Nat.cast_pow, ← Nat.cast_mul,
    χ_nat, χ_nat]
  push_cast
  congr 1
  rw [show (2:ℝ)^p = 2^(p-d) * 2^d by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

theorem χ_scaled_mul (h : d ≤ p) (x y : ℕ) :
    χ (scaled p d x * (y : Word p)) = χ ((x:Word d) * (y:Word d)) := by
  rw [← Nat.cast_mul, ← χ_scaled h, scaled, scaled, Nat.cast_mul, ← mul_assoc]

theorem χ_truncate (x : ℕ) (p : ℕ) :
    χ (x : Word p) = turn ((x % 2^p : ℕ) / (2:ℝ)^p) := by
  rw [χ_turn, ZMod.val_natCast]

theorem χ_high_bit (t : Word p) (k : ℕ) (h : k < p) :
    χ (t * 2^(p-(k+1))) = turn ((t.val % 2^(k+1) : ℕ) / (2:ℝ)^(k+1)) := by
  rw [mul_comm, ← χ_truncate, ← χ_scaled h, scaled, ZMod.natCast_zmod_val]

theorem sc_digits (p : ℕ) : sc p = sc 1 ^ p := by
  induction p with
  | zero => simp
  | succ p ih => rw [sc_add, ih, pow_succ]

end LinearQFT
