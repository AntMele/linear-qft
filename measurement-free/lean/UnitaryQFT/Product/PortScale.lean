import UnitaryQFT.Product.PortTables

/-! Explicit bounds on both tables, independent of the cyclic modulus. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Port
open Finset
open scoped Classical
variable {M p b T k g : ℕ} [NeZero M] [NeZero p] {I C : Type} [Fintype I] [Fintype C]

theorem tiny (hk : 1048576 ≤ k) (hc : Fintype.card C ≤ (2^k)^3)
    (ht : 16*(7*k*T+4) ≤ b) :
    (volume C T : ℝ)*(15/16)^b ≤ 1/16 := by
  let B := 2^k
  have hu : 1+Fintype.card C * mesh C ≤ 2^(7*k) := by
    have hh : 1048576 ≤ B := hk.trans (Nat.lt_two_pow_self.le)
    have h1 : Fintype.card C+1 ≤ 2*B^3 := by
      change Fintype.card C ≤ B^3 at hc
      have hh' : 1 ≤ B^3 := Nat.one_le_pow _ _ (by omega)
      omega
    unfold mesh
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul hc (Nat.mul_le_mul_left _ h1)) 1)
    rw [mul_comm 7,pow_mul]
    change 1 + B^3 * (65536*(2*B^3)) ≤ B^7
    nlinarith only [Nat.mul_le_mul_right (B^6) hh, Nat.one_le_pow 6 B (by omega)]
  have he : (volume C T : ℝ) ≤ 2^(7*k*T) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hu T
  have hq : (15/16:ℝ)^b ≤ (1/2)^(7*k*T+4) := by
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num) ht).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (mul_le_mul he hq (by positivity) (by positivity)).trans
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem flexible (hk : 1048576 ≤ k) (hb : k^12 ≤ b) (hupp : b ≤ 2^k) (hc : Fintype.card C = (2*k)^10) :
    bound C b ((2*k)^6) < 1 := by
  have hk' : 1 ≤ k := by omega
  have he : Fintype.card C ≤ (2^k)^3 := by
    apply le_trans _ ((hb.trans hupp).trans (Nat.le_self_pow (by decide) _))
    rw [hc]
    nlinarith only [Nat.mul_le_mul_right (k^10) (Nat.pow_le_pow_left hk 2),Nat.zero_le (k^10)]
  have hu : Fintype.card (Ports b) ≤ (2^k)^3 := by
    rw [Net.ports_card]
    apply le_trans _ (Nat.pow_le_pow_left hupp 3)
    have h : 1048576 ≤ b := hk.trans ((Nat.le_self_pow (by decide : 12 ≠ 0) k).trans hb)
    nlinarith [Nat.mul_le_mul_right (b^2) h]
  have h₁ := tiny (T := Fintype.card C) (b := b) hk he (by
    apply le_trans _ hb
    rw [hc]
    nlinarith only [Nat.mul_le_mul_right (k^11) hk,Nat.one_le_pow 11 k hk'])
  have h₂ := tiny (T := (2*k)^6) (b := Fintype.card C) hk hu (by
    rw [hc]
    nlinarith only [Nat.mul_le_mul_right (k^7) (Nat.pow_le_pow_left hk 3),Nat.one_le_pow 7 k hk'])
  unfold bound
  linarith

theorem small (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k) (hc : Fintype.card C = (2*k)^10) :
    bound C (2^k) ((2*k)^6) < 1 := by
  exact flexible hk hb le_rfl hc

end UnitaryQFT.Product.Cyclic.Port
