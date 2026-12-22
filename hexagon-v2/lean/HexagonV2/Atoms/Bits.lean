import HexagonV2.Atoms.Encoding
import HexagonV2.Atoms.High

/-!
# Equality of the physical selectors and the correction tests

The low selector reads either a suffix bit or an input offset. The high
selector reads an output word, a low bit of its frequency, or the sign.
-/

noncomputable section
namespace HexagonV2.Atoms
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Correction
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D : ℕ}

theorem low_matches (ht : t < q) (hq : q*(g+1) = 2^p) (x : Data q g) (d : Index q t g) :
    lowTest x (encode p d) = (tests q t g).input d x := by
  have hw := width_bound hq
  have hb := ht.trans_le hw
  obtain ⟨i,X⟩ := d
  have hl := (index_bound hq i).le
  rcases X with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a) <;>
    simp [lowTest, encode, hi, neg, left, word, shift, valF (word_bound hq).le, valF hl,
      valF hb.le, i.isLt, tests, Correction.bundle, wordTests, combine,
      pairTests, signTests, Correction.left, Correction.shift]

theorem high_matches (ht : t < q) (hq : q*(g+1) = 2^p) (y : Data q g)
    (hk : Overlap.valid (2^t) y.2) (d : Index q t g) :
    highTest y (encode p d) = (tests q t g).output d y := by
  have hw := width_bound hq
  have hb := ht.trans_le hw
  obtain ⟨i,X⟩ := d
  rcases X with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a) <;>
    simp [highTest, encode, hi, right, word, valF (word_bound hq).le, valF hw,
      valF hb.le, ZMod.val_natCast_of_lt hb, i.isLt, tests, Correction.bundle, wordTests, combine,
      pairTests, signTests, magnitude_bit ht y hk, sign_bit ht y hk]

end HexagonV2.Atoms
