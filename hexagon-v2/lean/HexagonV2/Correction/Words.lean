import HexagonV2.Correction.Products

/-!
# Which bits are tested

One index describes the suffix of the input after the two overlapping
words. Each coefficient uses either one bit from each side of the
transform or one input bit and the sign of a high output.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q r g : ℕ}

abbrev Data (q g : ℕ) := Source (2^q) g

def left (_i : Fin g) (a : Data q g) : ℕ := a.1.val

def shift (i : Fin g) (a : Data q g) : ℕ := (a.2 i).val

def right (i : Fin g) (b : Data q g) : ℕ :=
  (low ((Overlap.output (2^q) g).symm b) i.succ).val

def positivePart (r : ℕ) (k : ℤ) := if k < 0 then (k + 2^r).toNat else k.toNat

def magnitude (r : ℕ) (i : Fin g) (b : Data q g) : ℕ :=
  positivePart r (signed (b.2 i))

def negative (i : Fin g) (b : Data q g) := decide (signed (b.2 i) < 0)

theorem low_frac {a r : ℕ} (h : a < 2^r) :
    frac r a = (a:ℝ) / 2^r := by rw [frac,Nat.mod_eq_of_lt h]

theorem left_frac (i : Fin g) (a : Data q g) :
    frac (q*i.val) (left i a) = beta a.1 i := by
  simp [frac,beta,left,pow_mul]

theorem right_frac (i : Fin g) (b : Data q g) :
    frac q (right i b) = (right i b:ℝ)/2^q :=
  low_frac (ZMod.val_lt _)

theorem signed_frac (k : ℤ) (hk : |k| < (2:ℤ)^r) :
    frac r (positivePart r k) - (if k < 0 then 1 else 0) = (k:ℝ)/2^r := by
  have hh : |k| < ((2^r:ℕ) : ℤ) := by simpa using hk
  rw [abs_lt] at hh
  by_cases h : k < 0
  · have hi : positivePart r k < 2^r := by rw [positivePart,if_pos h]; norm_cast at *; omega
    rw [low_frac hi,positivePart,if_pos h,if_pos h,← Int.cast_natCast,Int.toNat_of_nonneg (by rw [abs_lt] at hk; linarith)]
    push_cast; field_simp
    ring
  · have hi : positivePart r k < 2^r := by rw [positivePart,if_neg h]; omega
    rw [low_frac hi,positivePart,if_neg h,if_neg h,sub_zero]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]

def tau : ℂ := 2 * ↑π * Complex.I

def unitCoeff (q : ℕ) := tau / 2^q

def largeCoeff (q r : ℕ) := tau * 2^r / 2^q

abbrev Terms (q r : ℕ) (i : Fin g) :=
  Fin (q*i.val) × Fin q ⊕ Fin r × Fin q ⊕ Fin (q*i.val) × Fin r ⊕ Fin (q*i.val)

def wordTests (q r : ℕ) (i : Fin g) : BitTests (Data q g) (Terms q r i) :=
  combine (pairTests (q*i.val) q (left i) (right i) (unitCoeff q))
    (combine (pairTests r q (shift i) (right i) (-largeCoeff q r))
      (combine (pairTests (q*i.val) r (left i) (magnitude r i) (largeCoeff q r))
        (signTests (q*i.val) (left i) (negative i) (-largeCoeff q r))))

abbrev Index (q r g : ℕ) := Σ i : Fin g, Terms q r i

def tests (q r g : ℕ) : BitTests (Data q g) (Index q r g) :=
  bundle (wordTests q r)

theorem high_out (b : Data q g) :
    high ((Overlap.output (2^q) g).symm b) = b.2 :=
  congrArg Prod.snd ((Overlap.output (2^q) g).apply_symm_apply b)

end HexagonV2.Correction
