import UnitaryQFT.Classical.Cost
import UnitaryQFT.Paper.WordSize

/-! Classical simulation in the proofs of the product and word batches.
At total width P = 2^p, the paper chooses the largest dyadic s₀ at
most κ(p+1). Here κ is the reciprocal of divisor C. The constant C
bounds both original simulations and is chosen before the correlation
and cubic updates. The updates work on the tables themselves. -/
namespace UnitaryQFT.Preprocessing
open Dyadic

def divisor (C : ℕ) := 2*(C+10)
def subword (C p : ℕ) := 2^Nat.log 2 ((p+1)/divisor C)
def tableSide (C p : ℕ) := 2^subword C p

variable {C p : ℕ}

theorem divisor_pos (C : ℕ) : 0 < divisor C := by unfold divisor; omega

theorem subword_bounds (hp : 2*divisor C ≤ p+1) :
    2 ≤ subword C p ∧ divisor C * subword C p ≤ p+1 ∧
      p+1 < 2 * divisor C * subword C p := by
  let t := (p+1)/divisor C
  have ht : 2 ≤ t := (Nat.le_div_iff_mul_le (divisor_pos _)).mpr hp
  have h₁ : subword C p ≤ t := Nat.pow_log_le_self _ (by omega : t ≠ 0)
  have h₂ : t < subword C p * 2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
  refine ⟨?_,?_,?_⟩
  · exact (by decide : 2 ≤ 2^1).trans
      (Nat.pow_le_pow_right (by decide) (Nat.log_pos (by decide) ht))
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (divisor_pos _)).mp h₁
  · rw [show 2*divisor C*subword C p = subword C p*2*divisor C by ring]
    exact (Nat.div_lt_iff_lt_mul (divisor_pos _)).mp h₂

theorem subword_packing (hp : 2*divisor C ≤ p+1) :
    2 ∣ subword C p ∧ subword C p ∣ wordWidth p ∧
      wordWidth p ≤ 1024 * divisor C * subword C p := by
  obtain ⟨ha,hb,hc⟩ := subword_bounds hp
  have hh : subword C p ≤ p+1 :=
    (Nat.le_mul_of_pos_left _ (divisor_pos C)).trans hb
  obtain ⟨hw,hw'⟩ := word_range p
  rw [←pow_succ', Nat.clog_pow _ _ (by decide)] at hw
  refine ⟨?_,?_,?_⟩
  · exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^1 ≤ 2^Nat.log 2 ((p+1)/divisor C) from ha))
  · exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show subword C p ≤ wordWidth p by omega))
  · linarith

theorem simulation_exponents (hp : 2*divisor C ≤ p+1) :
    2^(C*subword C p) ≤ 2^p ∧ tableSide C p ^ 10 ≤ 2^p := by
  have hh := (subword_bounds hp).2.1
  unfold divisor at hh
  rw [mul_assoc, add_mul] at hh
  rw [tableSide, ←pow_mul]
  constructor <;> apply Nat.pow_le_pow_right (by decide) <;> omega

/-- Count a cubic loop over the table side, including any fixed
polynomial in the bit length per arithmetic operation. -/
theorem table_updates (C d : ℕ) :
    ∃ B : ℕ, ∀ p : ℕ, 2*divisor C ≤ p+1 →
      tableSide C p ^ 3 * (p+1)^d ≤ B*2^p := by
  obtain ⟨A,hA⟩ := poly_exp d
  refine ⟨(2*divisor C)^d*A,fun p hp => ?_⟩
  have h₁ := (subword_bounds hp).2.2.le
  have h₂ := hA (subword C p)
  have h₃ : tableSide C p ^ 4 ≤ 2^p :=
    (Nat.pow_le_pow_right (by unfold tableSide; positivity) (by decide : 4 ≤ 10)).trans
      (simulation_exponents hp).2
  calc
    _ ≤ tableSide C p ^ 3 * (2*divisor C*subword C p)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    _ ≤ tableSide C p ^ 3 * ((2*divisor C)^d * (A*tableSide C p)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)
    _ = (2*divisor C)^d*A*tableSide C p ^ 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₃

/-- Both tables fit the same linear budget. The generation and
tabulation costs for the two seeds are explicit hypotheses, as is
the cost of all updates to the stored tables. -/
theorem simulation_cost (C d a : ℕ) :
    ∃ B : ℕ, ∀ p : ℕ, 2*divisor C ≤ p+1 → ∀ first second updates : ℕ,
      first ≤ a * 2^(C*subword C p) → second ≤ a * 2^(C*subword C p) →
      updates ≤ a * (tableSide C p ^ 3 * (p+1)^d) →
      first + second + updates ≤ B*2^p := by
  obtain ⟨b,hb⟩ := table_updates C d
  refine ⟨a+a+a*b,fun p hp first second updates hf hs hu => ?_⟩
  have he := Nat.mul_le_mul_left a (simulation_exponents hp).1
  rw [add_mul,add_mul,mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (hf.trans he) (hs.trans he))
    (hu.trans (Nat.mul_le_mul_left _ (hb p hp)))

end UnitaryQFT.Preprocessing
