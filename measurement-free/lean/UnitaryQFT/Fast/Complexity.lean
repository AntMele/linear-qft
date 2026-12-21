import UnitaryQFT.Fast.SquareRoot

/-! Classical bit complexity of the two integer operations needed
at the full precision. The subscript a denotes a width of 2^a. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}

open Newton

def time (a d : ℕ) := 2^a * (a+1)^d
def factor (k d : ℕ) := 2^k * (k+1)^d

theorem raise (a : ℕ) (h : d ≤ n) : time a d ≤ time a n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)

theorem shift (a k d : ℕ) : time (a+k) d ≤ factor k d * time a d := by
  unfold time factor
  rw [pow_add]
  calc
    _ ≤ 2^a*2^k*((k+1)*(a+1))^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = _ := by rw [mul_pow]; ring

theorem quasi_at (a d : ℕ) : time a d ≤ quasi d (2^a) := by
  have he : a+1 ≤ digits (2^a) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ']
    exact Nat.le_pow_clog (by decide) _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)

theorem count_bound (a : ℕ) : Newton.count (2^a+8)+1 ≤ 8*(a+1) := by
  have hh : (2^a+8).log2 < a+4 := by
    apply (Nat.log2_lt (n:=2^a+8) (by positivity)).mpr
    rw [pow_add]
    have : 0 < 2^a := by positivity
    omega
  unfold Newton.count
  omega

theorem sqrt_budget :
    ∃ B : ℕ, ∀ a X : ℕ, (sqrt a X).cost ≤ B*time a 17 := by
  obtain ⟨A,hA⟩ := multiply_budget
  obtain ⟨C,hC⟩ := scan_bound
  refine ⟨8*(3*(A*factor 5 16)+7*(C*33)),fun a X => ?_⟩
  have hw : precision (2^a+8)+1 ≤ 33*time a 16 := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (raise a (by decide : 0 ≤ 16)))
    simp only [time,pow_zero,mul_one]
    have hh := precision_le a
    rw [pow_add] at hh
    have : 0 < 2^a := by positivity
    omega
  have hh := (hC _).trans (Nat.mul_le_mul_left _ hw)
  have he : A*2^(a+5)*(a+5+1)^16 ≤ A*(factor 5 16*time a 16) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (shift a 5 16)
  refine (finish_cost (hA (a+5)) (2^a) X).trans ?_
  refine (Nat.mul_le_mul (count_bound a) (Nat.add_le_add (Nat.mul_le_mul_left _ he)
    (Nat.mul_le_mul_left _ hh))).trans_eq ?_
  unfold time
  ring

theorem arithmetic :
    ∃ K : ℕ, ∀ a : ℕ, Valid (multiply a) (2^a) ∧
      Budget (multiply a) (K*quasi 16 (2^a)) ∧
      ∀ X ≤ 2^(2^a), (sqrt a X).out = X.sqrt ∧ (sqrt a X).cost ≤ K*quasi 17 (2^a) := by
  obtain ⟨A,hA⟩ := multiply_budget
  obtain ⟨B,hB⟩ := sqrt_budget
  refine ⟨A+B,fun a => ⟨multiply_valid a,fun x y => ?_,fun X h => ⟨sqrt_correct h,?_⟩⟩⟩
  · refine (hA a x y).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul (by omega) (quasi_at ..)
  · exact (hB a X).trans (Nat.mul_le_mul (by omega) (quasi_at ..))

end UnitaryQFT.Preprocessing.Fast
