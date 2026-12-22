import HexagonV2.Atoms.Encoding

/-!
# Binary coefficients and the correction generator

A factor of eight in the binary coefficient converts π/4 to one full turn.
The lower bound on the width keeps the subtractions in the exponent exact.
-/

noncomputable section
namespace HexagonV2.Atoms
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Correction
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D : ℕ}

theorem dyadic {n a b : ℕ} (h : a+b+3 ≤ n) (s : ℂ) :
    Grouped.angle * (s / 2^(n-a-b-3)) =
      (2 * (↑Real.pi : ℂ) * s) * 2^a * 2^b / 2^n := by
  have e : (n-a-b-3)+a+b+3 = n := by omega
  conv_rhs => rw [← e, pow_add, pow_add, pow_add]
  unfold Grouped.angle
  push_cast
  field_simp
  ring

theorem coeff_matches (ht : t+3 ≤ q) (hq : q*(g+1) = 2^p) (d : Index q t g) :
    Grouped.angle * (sign (encode p d) / 2^cost q (encode p d)) =
      (tests q t g).coeff d := by
  have hw := width_bound hq
  have hb := (show t < q by omega).trans_le hw
  obtain ⟨i,X⟩ := d
  have hl := (index_bound hq i).le
  rcases X with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a) <;>
    simp only [cost, sign, encode, hi, neg, left, right, word, shift, valF (word_bound hq).le,
      valF hl, valF hw,
      valF hb.le, ZMod.val_natCast_of_lt hb, tests, Correction.bundle, wordTests, combine,
      pairTests, signTests, Sum.elim_inl, Sum.elim_inr, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, if_true, if_false] <;>
    rw [dyadic (by omega)] <;>
    simp only [unitCoeff, largeCoeff, tau, UnitaryQFT.Taylor.weight,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, pow_add] <;>
    field_simp

end HexagonV2.Atoms
