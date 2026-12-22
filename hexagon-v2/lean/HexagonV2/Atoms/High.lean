import HexagonV2.Atoms.Terms

/-!
# Reading the high output

On the accepted frequency window the low bits give the magnitude
modulo the window width. The next bit is the sign. For a negative
integer we compare the two binary complements of its predecessor.
-/

noncomputable section
namespace HexagonV2.Atoms
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Correction
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D : ℕ}

open HexagonV2.Overlap

theorem signed_bits (ht : t < q) (y : Word q)
    (hy : |signed y| < ((2^t : ℕ) : ℤ)) :
    (∀ i : Fin t, y.val.testBit i.val = (positivePart t (signed y)).testBit i.val) ∧
    y.val.testBit t = decide (signed y < 0) := by
  have hq := ZMod.val_lt y
  rw [abs_lt] at hy
  rw [signed] at hy ⊢
  by_cases hx : 2*y.val < 2^q
  · rw [if_pos hx] at hy ⊢
    have hb : y.val < 2^t := by omega
    have hn : ¬ (y.val : ℤ) < 0 := by omega
    rw [positivePart, if_neg hn, Int.toNat_natCast, Nat.testBit_lt_two_pow hb, decide_eq_false hn]
    exact ⟨fun _ => rfl, rfl⟩
  · rw [if_neg hx] at hy ⊢
    have hn : (y.val : ℤ) - (↑(2^q:ℕ) : ℤ) < 0 := by omega
    let a := 2^q-1-y.val
    have ha : a < 2^t := by unfold a; omega
    have hb : a < 2^q := by unfold a; omega
    have hc : y.val = 2^q-(a+1) := by unfold a; omega
    have he : positivePart t ((y.val:ℤ) - (↑(2^q:ℕ) : ℤ)) = 2^t-(a+1) := by
      rw [positivePart, if_pos hn, show (2:ℤ)^t = ↑(2^t : ℕ) by norm_cast]
      unfold a
      omega
    rw [he, decide_eq_true hn]
    constructor
    · intro i
      rw [hc, Nat.testBit_two_pow_sub_succ hb, Nat.testBit_two_pow_sub_succ ha,
        decide_eq_true (i.isLt.trans ht), decide_eq_true i.isLt]
    · rw [hc, Nat.testBit_two_pow_sub_succ hb, decide_eq_true ht, Nat.testBit_lt_two_pow ha]
      rfl

theorem magnitude_bit (ht : t < q) (y : Data q g) (hk : Overlap.valid (2^t) y.2)
    (i : Fin g) (b : Fin t) :
    (y.2 i).val.testBit b.val = (magnitude t i y).testBit b.val :=
  (signed_bits ht _ (hk i)).1 b

theorem sign_bit (ht : t < q) (y : Data q g) (hk : Overlap.valid (2^t) y.2)
    (i : Fin g) :
    (y.2 i).val.testBit t = negative i y :=
  (signed_bits ht _ (hk i)).2

end HexagonV2.Atoms
