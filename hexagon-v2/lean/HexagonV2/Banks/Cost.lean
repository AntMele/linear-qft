import HexagonV2.Banks.Position

/-!
# Width and depth of the banks

The table width is bounded by the size of the global table plus four
copies of the main input. Undoing the last coordinate change also has
linear cost since the word width is at most 2048p.
-/

noncomputable section
namespace HexagonV2.Banks
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Arrange HexagonV2.Atoms HexagonV2.Ports
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D u a b c : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem in_width (hq : q*(g+1) = 2^p) (hp : p ≤ u) :
    width (In q g) ≤ 2*2^u := by
  change width (Wide q (g+1) × Row q g) ≤ _
  rw [width_prod,wide_width,width_array,Fintype.card_fin,width_word]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  rw [mul_comm g]
  rw [Nat.mul_succ] at hq ⊢
  omega

theorem table_width (hm : m*2^D = 2^p) (hp : p ≤ u) :
    width (Table m D u) ≤ 5*2^u := by
  unfold Table Lookup.Data
  rw [width_prod,width_array,Fintype.card_fin,width_word,width_word,pow_add,← mul_assoc,hm]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  omega

theorem move_budget (hp : 16 ≤ p) (hqt : t+128*p ≤ q) (hq : q*(g+1) = 2^p)
    (hu : p ≤ u) (hb : q ≤ 2048*p) (a : ℕ) :
    a*((g+1)*(q+1)) ≤ 2*a*2^u ∧ a*(q+1) ≤ 2049*a*p := by
  have he : (g+1)*(q+1) ≤ 2*2^u := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    have hk := Nat.le_mul_of_pos_left (g+1) (show 0 < q by omega)
    rw [mul_add,mul_one,mul_comm (g+1)]
    omega
  constructor
  · rw [mul_comm 2 a,mul_assoc]
    exact Nat.mul_le_mul_left _ he
  · rw [mul_comm 2049 a,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

def price (a : ℕ) := 20000*a+256

theorem price_width (a u : ℕ) :
    price a * 2^u = 20000*(a*2^u)+256*2^u := by unfold price; ring

theorem price_depth (a p : ℕ) :
    price a * p = 20000*(a*p)+256*p := by unfold price; ring

end HexagonV2.Banks
