import LinearQFT.Compiler.Compile
import LinearQFT.Scaling.Parameters
import LinearQFT.Scaling.Classical

/-! Fewer than a linear number of slots, even after charging a squared logarithm per slot. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Scaling Filter

variable {P d n : ℕ} {ε : ℝ}

def window (n : ℕ) := bits n / 2

def stateDigits (d n : ℕ) := (d+8)*bits n

theorem stateDigits_min (n d : ℕ) : 3 ≤ stateDigits d n := by
  unfold stateDigits
  have := Nat.mul_le_mul_left (d+8) (bits_one n)
  omega

theorem window_enough (P : ℕ) (hn : 2 ≤ n) :
    P * bits n ≤ 3 * P * window n := by
  have h : 2 ≤ bits n := by
    by_contra hc
    exact (bits_fit n).not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : bits n ≤ 1)).trans (by simpa using hn))
  rw [mul_comm 3,mul_assoc]
  exact Nat.mul_le_mul_left _ (by unfold window; omega)

theorem table_size (P : ℕ) :
    ∀ᶠ n in atTop, slots (P*bits n) (window n)*bits n^2 ≤ n := by
  filter_upwards [bits_pow_eventually 8,eventually_ge_atTop (2^(2*P)),eventually_gt_atTop 0]
    with n hb hp hn
  have hP : 2*P ≤ bits n := by
    by_contra he
    exact (bits_fit n).not_ge ((Nat.pow_le_pow_right (by decide) (by omega : bits n ≤ 2*P)).trans hp)
  have he : (2^window n)^2 ≤ 2*n := by
    rw [← pow_mul]
    calc
      _ ≤ 2^bits n := Nat.pow_le_pow_right (by decide) (by unfold window; omega)
      _ = 2*2^Nat.log 2 n := by rw [bits,pow_succ,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')
  have hc : 2*P^2 ≤ bits n^2 := by nlinarith
  apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
  calc
    _ = P^2 * (2^window n)^2 * bits n^6 := by unfold slots; ring
    _ ≤ P^2 * (2*n) * bits n^6 := by gcongr
    _ = (2*P^2) * bits n^6 * n := by ring
    _ ≤ bits n^2 * bits n^6 * n := by gcongr
    _ = bits n^8*n := by ring
    _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hb

theorem slots_le (h : slots (P*bits n) (window n)*bits n^2 ≤ n) :
    slots (P*bits n) (window n) ≤ n :=
  (Nat.le_mul_of_pos_right _ (pow_pos (bits_pos _) _)).trans h

theorem noise_bound (hn : 0 < n) (h : Accuracy n d ε)
    (hs : slots (P*bits n) (window n) ≤ n) :
    noise (P*bits n) (window n) (stateDigits d n) ≤ ε/2 := by
  have hc := (div_le_iff₀ h.1).mp (ceilingBound hn h)
  have hu : (slots (P*bits n) (window n) : ℝ) ≤ n := by exact_mod_cast hs
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [noise,stateDigits,div_le_iff₀ (by positivity)]
  linarith

end LinearQFT.Compiler
