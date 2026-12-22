import UnitaryQFT.Reciprocal.Degrees

/-! There are four signed coordinates and P positions per slot. If the positions sum to more than P, the product has modulus at most 2⁻ᴾ. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Reciprocal

open Digits Inverse Calibration Recenter
open scoped Classical
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

theorem choices_card (k p : ℕ) : Fintype.card (Choices k p) = 2^(p*k) := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,pow_mul]

theorem positions_card (n p : ℕ) : Fintype.card (Positions n p) = 2^((p+2)*n) := by
  simp only [Positions,Digit,Tags,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    ZMod.card,Fintype.card_fin,pow_mul,pow_add]
  ring

noncomputable def clipped (t : Digits.Data) (s : ℕ) (j : Choices k p) (u : Positions n p) :=
  if places u ≤ 2^p then piece t s j u else 0

noncomputable def kept (t : Digits.Data) (s : ℕ) (j : Choices k p) :=
  ∑ u : Positions (used j) p, clipped t s j u

theorem digit_bound (h : Valid t s p) (j : Choices k p) :
    ‖value t s j-kept t s j‖ ≤ 2^((p+2)*(used j)) * (1 / 2^(2^p)) := by
  rw [←piece_sum h,kept,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hh (u : Positions (used j) p) :
      ‖piece t s j u - clipped t s j u‖ ≤ 1 / 2^(2^p) := by
    unfold clipped
    split
    · simp
    next ht =>
      rw [sub_zero]
      exact (piece_norm _ _).trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (le_of_not_ge ht)))
  apply (sum_le_sum (fun u _ => hh u)).trans
  rw [sum_const,card_univ,positions_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

noncomputable def retained (t : Digits.Data) (s K : ℕ) (j : Choices k p) : ℂ :=
  if used j ≤ K then kept t s j / 2^(amount p (used j)) else 0

theorem exponents (hp : 0 < p) (j : Choices k p) :
    (p+2)*(used j) + 2*(p*k) ≤ amount p (used j) := by
  have hn : k ≤ used j := Nat.le_add_right _ _
  have := Nat.mul_le_mul_left p hn
  have := Nat.le_mul_of_pos_left (used j) hp
  unfold amount
  rw [mul_left_comm p 32,add_mul]
  omega

theorem long_exponents (hK : 2^p ≤ p*K) (j : Choices k p) (hu : ¬used j ≤ K) :
    2^p + 2*(p*k) ≤ amount p (used j) := by
  have := hK.trans (Nat.mul_le_mul_left p (le_of_not_ge hu))
  have := Nat.mul_le_mul_left p (show k ≤ used j from Nat.le_add_right _ _)
  unfold amount
  rw [mul_left_comm p 32]
  omega

end Reciprocal

end UnitaryQFT.Preprocessing.Wired
