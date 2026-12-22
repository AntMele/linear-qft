import HexagonV2.Ports.Setup
import HexagonV2.Frame.Family
import HexagonV2.Frame.Padding
import UnitaryQFT.Classical.Cost

/-!
# Eventual logarithmic bounds for the local record size

We apply the polynomial bound to one more power than needed. After
canceling that power the fixed coefficient can be made arbitrarily
small relative to the record precision.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired

variable {p q t g m D h u v w n H k a b c s r e L : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem eventual_log_power (a d : ℕ) :
    ∃ p₀, ∀ p : ℕ, p₀ ≤ p → a * (Nat.clog 2 p)^d ≤ p := by
  obtain ⟨A,hA⟩ := UnitaryQFT.Preprocessing.poly_exp (d+1)
  refine ⟨2^(2*a*A+1),fun p hp => ?_⟩
  let L := Nat.clog 2 p
  have hL : 2*a*A+1 ≤ L := by
    have hh := Nat.clog_mono_right 2 hp
    rwa [Nat.clog_pow _ _ (by decide)] at hh
  have hl : 1 ≤ p := le_trans (Nat.pow_pos (by decide : 0 < 2)) hp
  have hu : 2^L ≤ 2*p := (Frame.round_up p hl).2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L by omega)
  calc
    _ = a * L^(d+1) := by rw [pow_succ,mul_assoc]
    _ ≤ a * (A * 2^L) := Nat.mul_le_mul_left _ (hA L)
    _ ≤ a * (A * (2*p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
    _ = p * (2*a*A) := by ring
    _ ≤ p * L := Nat.mul_le_mul_left _ (by omega)

theorem eventual_local (e : ℕ) :
    ∃ p₀, ∀ p : ℕ, p₀ ≤ p →
      (10*Nat.clog 2 p + 19)^4 ≤ p ∧ 3*e*(10*Nat.clog 2 p + 19)^3 ≤ p := by
  obtain ⟨p₀,hp₀⟩ := eventual_log_power ((3*e+1)*29^4) 4
  refine ⟨max p₀ 2,fun p hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hp
  have hl := Nat.clog_pos (by decide : 1 < 2) h₂
  let D := 10*Nat.clog 2 p+19
  have hd : D ≤ 29*Nat.clog 2 p := by unfold D; omega
  have hh : (3*e+1)*D^4 ≤ p := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 4)).trans
    rw [mul_pow,←mul_assoc]
    exact hp₀ p h₁
  refine ⟨(Nat.le_mul_of_pos_left _ (Nat.succ_pos (3*e))).trans hh,?_⟩
  exact (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) (by decide))).trans hh

end HexagonV2.Ports
