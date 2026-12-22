import HexagonV2.Combinations.Weights
import HexagonV2.Routed.Amounts

/-!
# Width of the random bits and the corresponding masks

The masks omit the independent draws used by the factorial test and
the fresh bits of the payment test. Their full width and the maximum
payment together fit in the integer register used for approval.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open HexagonV2.Transport HexagonV2.Marks

variable {p q t g m D h u v w n H k a b c s r e B : ℕ}
  {A : Type} [Reg A] [Fintype A] [DecidableEq A]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open HexagonV2.Atoms HexagonV2.Lookup

set_option synthInstance.maxSize 4096

theorem width_bits (T : HexagonV2.Degrees.Sampler m p a)
    (R : Replicator m n p k c) (K : Checker n p (2^h) r)
    (L : BatchReader n h k (D+2) u e) :
    width (Bits T R K L) =
      width (Masks T R K L) + n*2^h*(7*p) + (3 + 8*2^p) := by
  simp only [Bits, Masks, Trial, Draw, Draws, Pay.Coins, Pay.Fresh,
    width_prod, width_word, width_array, Fintype.card_fin, width_bool]
  ring

theorem Setup.width_masks (Z : Setup p q t g s c r e B)
    (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
    (R : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
    (K : Checker (2^s*2^Z.k) p (2^Z.h) r)
    (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e) :
    width (Masks T R K L) ≤ (2+c+(7+r+6*e)*B)*2^p := by
  have ht := T.width_le.trans (Nat.mul_le_mul_left _
    ((Nat.mul_le_mul_left (2^Z.w) Z.localSize).trans_eq Z.groups))
  have hr := R.width_le.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) Z.kk))
  have hk : width K.Coins ≤ r*(B*2^p) :=
    K.width_le.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ Z.sortBound)
  have hl := L.width_le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add Z.localBound Z.globalBound))
  have hs : (2^s*2^Z.k) * (2^Z.h * (4*p+7)) ≤ 7 * (B*2^p) := by
    calc
      _ = (2^s*2^Z.k) * 2^Z.h * (4*p+7) := by ring
      _ ≤ (2^s*2^Z.k) * 2^Z.h * (7*(p+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 7 * ((2^s*2^Z.k) * 2^Z.h * (p+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ Z.slot_volume
  have hw : width (Sheet (2^s*2^Z.k) (2^Z.h) (Label p)) ≤ 7 * (B*2^p) := by
    change width (Fin (2^s*2^Z.k) → Fin (2^Z.h) → Label p) ≤ _
    rw [width_array, width_array, width_label, Fintype.card_fin, Fintype.card_fin]
    exact hs
  have hw' : width (Side → L.Coins) ≤ 3 * (e * (B*2^p + B*2^p)) := by
    rw [width_array, show Fintype.card Side = 3 by decide]
    exact Nat.mul_le_mul_left _ hl
  unfold Masks Extra
  rw [width_prod, width_prod, width_prod, width_prod]
  refine (Nat.add_le_add ht (Nat.add_le_add hw (Nat.add_le_add hr
    (Nat.add_le_add hk hw')))).trans_eq ?_
  ring

theorem register_size (s c r e B a : ℕ) : ∃ C : ℕ,
  ∀ {p q t g : ℕ}, C ≤ p → ∀ (Z : Setup p q t g s c r e B)
      (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
      (R : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
      (K : Checker (2^s*2^Z.k) p (2^Z.h) r)
      (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e),
    width (Bits T R K L) ≤ C*2^p ∧
    width (Masks T R K L) + 3 + 8*2^p < 2^(8*p) ∧
    width (Masks T R K L) ≤ C*2^p := by
  let C := 2+c+(7+r+6*e)*B+7*B+11
  refine ⟨C,?_⟩
  intro p q t g hp Z T R K L
  have hm := Z.width_masks T R K L
  have hd : (2^s*2^Z.k)*2^Z.h*(7*p) ≤ 7 * (B*2^p) := by
    calc
      _ ≤ (2^s*2^Z.k)*2^Z.h*(7*(p+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 7 * ((2^s*2^Z.k)*2^Z.h*(p+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ Z.slot_volume
  rw [width_bits]
  have hw : width (Masks T R K L) + (2^s*2^Z.k)*2^Z.h*(7*p) + (3+8*2^p) ≤ C*2^p := by
    have hc : 3 + 8*2^p ≤ 11*2^p := by have := Nat.one_le_pow p 2 (by decide); omega
    exact (Nat.add_le_add (Nat.add_le_add hm hd) hc).trans_eq (by unfold C; ring)
  have he : C*2^p < 2^(8*p) := by
    calc
      _ < 2^p*2^p := Nat.mul_lt_mul_of_pos_right (hp.trans_lt Nat.lt_two_pow_self) (by positivity)
      _ = 2^(p+p) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hw, by omega, by omega⟩

end HexagonV2.Ports
