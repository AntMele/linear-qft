import HexagonV2.Parameters.Growth

/-!
# Slot counts and description lengths

A factor of 64 between groups and record capacity covers the two
degree lists. The remaining estimates compare powers of two after
rounding the logarithm of p upwards.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired

variable {p q t g m D h u v w n H k a b c s r e L : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem enough_records (hL : 2^L ≤ 2*p) (he : w+h+L = p) :
    2^w + (Select.slots p + extra p) / 2^h ≤ 2^(w+6) := by
  have hh : Select.slots p ≤ 4*2^w*2^h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^L by positivity)
    calc
      _ ≤ Select.slots p * (2*p) := Nat.mul_le_mul_left _ hL
      _ = 2 * (Select.slots p*p) := by ring
      _ ≤ 2 * (2*2^p) := Nat.mul_le_mul_left _ (Select.slots_space p)
      _ = 4*2^w*2^h*2^L := by rw [←he,pow_add,pow_add]; ring
  have hs : Select.slots p + extra p ≤ 24*2^w*2^h := by
    unfold extra
    ring_nf at hh ⊢
    omega
  have hd := Nat.div_le_div_right (c:=2^h) hs
  rw [Nat.mul_div_cancel _ (by positivity)] at hd
  rw [pow_add]
  omega

theorem batch_room (hs : u+1 ≤ 2^(L+2)) (he : s+k+h+(L+2) ≤ u) :
    (2^s*2^k)*2^h*(u+1) ≤ 2^u := by
  apply (Nat.mul_le_mul_left _ hs).trans
  rw [←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) he

theorem local_room (hD : (D+2+1)^4 ≤ p) (hL : p ≤ 2^L) (he : h+L ≤ D+2) :
    2^h*(D+2+1)^4 ≤ 2^(D+2) := by
  apply (Nat.mul_le_mul_left _ (hD.trans hL)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) he

theorem global_room (hs : u+1 ≤ 2^(L+2)) (he : k+(L+2)*4 ≤ u) :
    2^k*(u+1)^4 ≤ 2^u := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 4)).trans
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) he

theorem enough_sort_bits (hr : r ≤ p) (hp : p+1 ≤ 2^(L+1)) (he : 1+(L+1)*3 ≤ h) :
    2*r*(p+1)^3 ≤ p*2^h := by
  calc
    _ ≤ 2*p*(2^(L+1))^3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.pow_le_pow_left hp 3)
    _ = p*2^(1+(L+1)*3) := by rw [pow_add 2 1,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)

theorem enough_global_bits (hc : e ≤ p) (hL : p ≤ 2^L) (hu : u+1 ≤ 2^(L+2))
    (he : 6+L+(L+2)*3 ≤ D) : 48*e*(u+1)^3 ≤ 2^D := by
  apply (Nat.mul_le_mul (Nat.mul_le_mul (show 48 ≤ 2^6 by decide) (hc.trans hL))
    (Nat.pow_le_pow_left hu 3)).trans
  rw [←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) he

theorem sort_volume (hp : p+1 ≤ 2^(L+1)) (he : k+(L+1)*3 ≤ p+12) :
    (2^s*2^k)*(p+1)^3 ≤ 2^(s+12)*2^p := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 3)).trans
  rw [←pow_mul,←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem eighth_power (p : ℕ) : Correction.eighth p * 8 = 2^(10+Nat.clog 2 p) := by
  rw [Correction.eighth,show (8:ℕ) = 2^3 by decide,←pow_add]
  congr 1
  omega

end HexagonV2.Ports
