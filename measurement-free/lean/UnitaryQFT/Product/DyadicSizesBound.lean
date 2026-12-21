import UnitaryQFT.Product.FixedCostRate

/-! Explicit bounds on the word width and the smallest dyadic block.
The point of the fourth-power estimate is to verify the depth
condition even when the degree and the alphabet are large. -/
namespace UnitaryQFT.Product.Cyclic.Fixed
open Filter

variable {s n t b p q k a : ℕ}

private theorem eighth_power (ht : 128 ≤ t) : (t+1)^8 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128^8)
    calc
      _ = (128*(t+1+1))^8 := (mul_pow ..).symm
      _ ≤ (129*(t+1))^8 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 129^8 * 2^t := by rw [mul_pow]; exact Nat.mul_le_mul_left _ ih
      _ ≤ (128^8 * 2) * 2^t :=
        Nat.mul_le_mul_right _ (by decide : 129^8 ≤ 128^8 * 2)
      _ = _ := by rw [pow_succ]; ring

/-- For every fixed coefficient, the fourth power of the bit length
is eventually small compared with the input length. -/
theorem quartic (A : ℕ) :
    ∀ᶠ s : ℕ in atTop, A * (Nat.log 2 s + 1)^4 < s := by
  refine (eventually_ge_atTop (2^(128+2*Nat.clog 2 A) : ℕ)).mono fun s hs => ?_
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hs
  have hp : 0 < s := lt_of_lt_of_le (by positivity) hs
  let t := Nat.log 2 s
  have hu : A^2 < 2^t := by
    calc
      _ ≤ (2^Nat.clog 2 A)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
      _ < _ := by
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by unfold t; omega)
  apply lt_of_lt_of_le _ (Nat.pow_log_le_self 2 hp.ne')
  by_contra! hle
  have hlt : (A*(t+1)^4)^2 < (2^t)^2 := by
    rw [mul_pow,← pow_mul, sq (2^t)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (A^2)
      (eighth_power (t := t) (by unfold t; omega))) (Nat.mul_lt_mul_of_pos_right hu (by positivity))
  exact hlt.not_ge (Nat.pow_le_pow_left hle 2)

private theorem round_up (hn : 0 < n) : 2^Nat.clog 2 n ≤ 2*n := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h|h
  · subst n
    simp
  have h₁ := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
  have h₂ : 2^Nat.clog 2 n ≤ 2^((Nat.clog 2 n).pred+1) :=
    Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one]; omega)
  rw [pow_succ] at h₂
  omega

def widthIndex (b s : ℕ) := Nat.clog 2 (b*(Nat.log 2 s + 1))

theorem rounded_width (hb : 0 < b) (s : ℕ) :
    b*(Nat.log 2 s+1) ≤ 2^widthIndex b s ∧
    2^widthIndex b s ≤ 2*b*(Nat.log 2 s+1) := by
  rw [mul_assoc 2]
  exact ⟨Nat.le_pow_clog (by decide) _,round_up (by positivity)⟩

/-- The factor 2^z rounds the binary logarithm of p up to a power of
two. Each degree divides the resulting base size. -/
theorem rounded_base (hp : 2 ≤ p) (k : ℕ) :
    ∃ a z : ℕ, a = 2^z*(2^k)^2 ∧ p ≤ 2^(2*a) ∧ a ≤ p*(2^k)^2 ∧
      Nat.clog 2 p ≤ 2^z ∧ 2^z ≤ 2*Nat.clog 2 p := by
  let u := Nat.clog 2 p
  let z := Nat.clog 2 u
  have hu : 0 < u := Nat.clog_pos (by decide) hp
  have hz : u ≤ 2^z := Nat.le_pow_clog (by decide) _
  have he : z ≤ Nat.log 2 p := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
        (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self))
  refine ⟨2^z*(2^k)^2,z,rfl,?_,?_,hz,round_up hu⟩
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    exact hz.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  · exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) he).trans
      (Nat.pow_log_le_self _ (by omega)))

end UnitaryQFT.Product.Cyclic.Fixed
