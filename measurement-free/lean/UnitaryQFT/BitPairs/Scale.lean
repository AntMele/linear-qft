import UnitaryQFT.BitPairs.Reindex

/-! The denominator of a bit pair is determined by the distance between its output position and the reversed input position. No rounding is used in this change of indices. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace BitPairs

open Taylor
variable {p q r a b s t i j w n G F H P d m u k N : ℕ}


def reverseBit (x : Word P) (j : ℕ) := if j < P then bit x (P-1-j) else false

theorem word_bit (x : Word P) (a : ℕ) (ht : t < q) :
    (wordDigit q x.val a).testBit t = bit x (q*a+t) := by
  rw [wordDigit,←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,add_comm]
  simp [ht,bit]

theorem reverse_index (x : Word (q*r)) (k : PairIndex q r) :
    reverseBit x (q*r-1-right k) = readX k x := by
  have hh := (bounds k).2
  rw [reverseBit,if_pos (by omega),show q*r-1-(q*r-1-right k)=right k by omega,
    readX,word_bit _ _ (narrow k)]
  rfl

theorem forward_index (y : Word (q*r)) (k : PairIndex q r) :
    bit y (output k) = readY k y := by rw [readY,word_bit _ _ k.2.1.isLt];rfl

theorem exponent_eq (he : q/2+q/2=q) (hq : 0 < q) {k : PairIndex q r}
    (h : k.1.1.val+k.1.2.val+2 ≤ r) :
    q*(r-(k.1.1.val+k.1.2.val)) =
      k.2.1.val+k.2.2.val+exponent (output k) (q*r-1-right k) := by
  have hu := (gap hq ((included he hq k).mpr h)).1
  have hh := (bounds k).2
  rw [Nat.mul_sub,mul_add,exponent]
  unfold output right at *
  omega

theorem coefficient (he : q/2+q/2=q) (hq : 0 < q) {k : PairIndex q r}
    (h : k.1.1.val+k.1.2.val+2 ≤ r) :
    (scale k:ℂ) = 1/2^exponent (output k) (q*r-1-right k) := by
  simp only [Taylor.scale,omittedWeight,if_pos h,Taylor.weight,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [←pow_mul,exponent_eq he hq h,pow_add,pow_add]
  field_simp

noncomputable def pair (e : ℕ) (x y : Bool) : ℂ :=
  1/2^e * (if y then 1 else 0) * (if x then 1 else 0)

noncomputable def raw (q : ℕ) (x y : Word P) (i j : ℕ) :=
  if skipped q i j then pair (exponent i j) (reverseBit x j) (bit y i) else 0

theorem sum_pairs (he : q/2+q/2=q) (hq : 0 < q) (x y : Word (q*r)) :
    (∑ i ∈ range (q*r), ∑ j ∈ range (q*r), raw q x y i j) = (residual q r x y:ℂ) := by
  unfold raw
  rw [reindex he hq (fun i j => pair (exponent i j) (reverseBit x j) (bit y i)),←scale_identity]
  refine sum_congr rfl fun k _ => ?_
  split
  · next h => rw [coefficient he hq h,pair,reverse_index,forward_index]
  · next h => simp [Taylor.scale,omittedWeight,h]

end BitPairs

end UnitaryQFT.Preprocessing.Wired
