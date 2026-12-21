import UnitaryQFT.Fourier.Average

/-!
# The retained and omitted phases in Section IV.A

We count the words of both integers from the least significant end.
If the paper calls the two words xⱼ and yᵢ, their indices here are r-j
and i-1. Thus the sum d of the indices satisfies d+1 = r on the
diagonal of the phase triangle, and d+2 = r for adjacent words.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset

def wordDigit (q x i : ℕ) := x / (2^q)^i % 2^q

theorem word_decomposition (q r : ℕ) (x : Word (q*r)) :
    ∑ i ∈ range r, (2^q)^i * wordDigit q x.val i = x.val := by
  have prefixSum (a k : ℕ) :
      ∑ i ∈ range k, (2^q)^i * wordDigit q a i = a % (2^q)^k := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih => rw [sum_range_succ, ih]; exact Nat.mod_pow_succ.symm
  rw [prefixSum, ← pow_mul, Nat.mod_eq_of_lt (ZMod.val_lt x)]

def retainedTerm (q r d x y : ℕ) : ℝ :=
  if d+1 = r then (x:ℝ) * y / 2^q
  else if d+2 = r then ((x / 2^(q/2) : ℕ) : ℝ) * y / (2^q * 2^(q/2))
  else 0

def residualTerm (q r d x y : ℕ) : ℝ :=
  if d+2 < r then (x:ℝ) * y / (2^q)^(r-d)
  else if d+2 = r then ((x % 2^(q/2) : ℕ) : ℝ) * y / (2^q)^2
  else 0

/-- Adjacent words contribute both a retained part and an omitted part. -/
theorem adjacent_terms (q x y : ℕ) (even : q/2 + q/2 = q) :
    ((x / 2^(q/2) : ℕ) : ℝ) * y / (2^q * 2^(q/2)) +
    ((x % 2^(q/2) : ℕ) : ℝ) * y / (2^q)^2 = (x:ℝ) * y / (2^q)^2 := by
  have hm : (2:ℝ)^q = 2^(q/2) * 2^(q/2) := by rw [← pow_add, even]
  have hx := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div x (2^(q/2)))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hx
  rw [hm, ← hx]
  field_simp
  ring

/-- Each pair of words reproduces its exact Fourier phase. Pairs outside
the phase triangle contribute an integer number of turns. -/
theorem split_term (q r d x y : ℕ) (even : q/2 + q/2 = q) :
    turn (retainedTerm q r d x y + residualTerm q r d x y) =
      turn (((2:ℝ)^q)^d * x * y / ((2:ℝ)^q)^r) := by
  by_cases h : r ≤ d
  · have eq : ((2:ℝ)^q)^d = ((2:ℝ)^q)^r * ((2:ℝ)^q)^(d-r) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [eq, mul_assoc, mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
    have hz := turn_nat ((2^q)^(d-r) * (x * y))
    push_cast at hz
    rw [hz]
    simp [retainedTerm, residualTerm, show d+1 ≠ r by omega,
      show d+2 ≠ r by omega, show ¬ d+2 < r by omega]
  have eq : ((2:ℝ)^q)^r = ((2:ℝ)^q)^d * ((2:ℝ)^q)^(r-d) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [eq, mul_assoc, mul_div_mul_left _ _ (by positivity)]
  congr 1
  by_cases h₁ : d+1 = r
  · simp [retainedTerm, residualTerm, h₁, show r-d = 1 by omega,
      show ¬ d+2 < r by omega, show d+2 ≠ r by omega]
  by_cases h₂ : d+2 = r
  · simp only [retainedTerm, residualTerm, if_neg h₁, if_pos h₂,
      if_neg (show ¬ d+2 < r by omega), show r-d = 2 by omega]
    exact adjacent_terms q x y even
  simp [retainedTerm, residualTerm, h₁, h₂, show d+2 < r by omega]

def wordPhase (q r : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : Angle (q*r) :=
  fun x y => ∑ i ∈ range r, ∑ j ∈ range r,
    f (i+j) (wordDigit q x.val i) (wordDigit q y.val j)

def near (q r : ℕ) := wordPhase q r (retainedTerm q r)
def residual (q r : ℕ) := wordPhase q r (residualTerm q r)

private theorem turn_sum (r : ℕ) (f : ℕ → ℝ) :
    turn (∑ i ∈ range r, f i) = ∏ i ∈ range r, turn (f i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, turn_add, ih, prod_range_succ]

theorem split_words (q r : ℕ) (even : q/2 + q/2 = q) (x y : Word (q*r)) :
    turn (near q r x y + residual q r x y) = χ (x*y) := by
  have hxy : χ (x*y) = turn ((x.val:ℝ) * y.val / 2^(q*r)) := by
    rw [← Nat.cast_mul, ← χ_nat, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have expansion (u : Word (q*r)) :
      (u.val:ℝ) = ∑ i ∈ range r, ((2:ℝ)^q)^i * (wordDigit q u.val i:ℝ) := by
    have hu := congrArg (Nat.cast : ℕ → ℝ) (word_decomposition q r u)
    push_cast at hu
    exact hu.symm
  rw [hxy, expansion x, expansion y, pow_mul (2:ℝ)]
  simp only [near, residual, wordPhase, ← sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_div, turn_sum]
  conv_rhs => rw [prod_comm]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [split_term _ _ _ _ _ even, pow_add]
  congr 1
  ring

/-- Lemma IV.2 with the paper's explicit high-half couplings and residual. -/
theorem word_averaging (q r : ℕ) (even : q/2 + q/2 = q) (A : Sq (Word (q*r))) :
    shiftAverage (near q r) (residual q r) A =
      (((retainedMatrix (near q r))ᴴ * A).trace / (2:ℂ)^(q*r)) • qft (q*r) :=
  averaging _ _ (split_words q r even) A

end UnitaryQFT
