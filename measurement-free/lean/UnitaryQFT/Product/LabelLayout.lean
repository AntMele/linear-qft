import UnitaryQFT.Product.LabelArithmetic
import UnitaryQFT.Product.RemainderPad

/-! A record for the small correction. The first flag says that the
five indices are in range. The next two indicate a nonzero and a
negative coefficient. We retain the two addresses even if they point
into the zero padding of the final chunks. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding

variable {s p q : ℕ}

abbrev Header (s : ℕ) :=
  Bool × (Bool × Bool) × Word (logSize s + 2) × Word (logSize s) × Word (logSize s)

def describe (i : Label s p q) : Header s :=
  let t := sign s p (offset i) i.2.1.val
  (true,(decide (t ≠ 0),decide (t = -1)),↑(exponent i),
    ↑(i.2.2.1.val + q*i.1.1.val),↑(i.2.2.2.val + q*i.1.2.val))

def header (p q : ℕ) (z : Padded s) : Header s :=
  (unpack p q z).elim (zeros (Header s)) describe

def live (p q : ℕ) (z : Padded s) : Bool :=
  decide (z.1.1.val < blocks s q) && decide (z.1.2.val < blocks s q) &&
    decide (z.2.1.val < steps s p+1) && decide (z.2.2.1.val < q) && decide (z.2.2.2.val < q)

def delta (q : ℕ) (z : Padded s) := q*z.1.1.val + q*z.1.2.val

def polarity (s p a l : ℕ) : Bool × Bool :=
  let pos := decide (p+a < s) && decide (l < 1)
  let neg := decide (a < s) && decide (s ≤ p+a) && decide (1 ≤ l)
  (!(!pos && !neg),neg)

def rawHeader (p q : ℕ) (z : Padded s) : Header s :=
  (true,polarity s p (delta q z) z.2.1.val,
   ↑(shift s p (delta q z) z.2.1.val - (z.2.2.1.val + z.2.2.2.val)),
   ↑(z.2.2.1.val + q*z.1.1.val),↑(z.2.2.2.val + q*z.1.2.val))

theorem polarity_eq (s p a l : ℕ) :
    polarity s p a l = (decide (sign s p a l ≠ 0),decide (sign s p a l = -1)) := by
  unfold polarity sign
  split_ifs <;> simp only [show ∀ x y : ℕ, (x < y) ↔ ¬ y ≤ x by omega,
    show (1 ≤ l) ↔ ¬ l = 0 by omega] <;> simp_all
  omega

theorem header_eq : header (s:=s) p q =
    fun z => if live p q z then rawHeader p q z else zeros _ := by
  funext z
  unfold header unpack
  split <;> rename_i h <;> simp [live,and_assoc,h,rawHeader,polarity_eq,delta,
    describe,exponent,offset]

theorem header_pack (hp : p = 8*q) (hq : 0 < q) (hs : p ≤ s) (i : Label s p q) :
    header p q (pack i) = describe i := by
  simp [header,unpack_pack hp hq hs]

theorem power_describe (hp : 0 < p) (hs : p ≤ s) (i : Label s p q) :
    (describe i).2.2.1.val = exponent i := by
  have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have := exponent_bound hp hs i
  simp only [describe, ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt (by rw [pow_add]; omega)]

theorem address_lt (hs : q ≤ s) (a : Fin (blocks s q)) (i : Fin q) :
    i.val + q*a.val < 2^logSize s := by
  have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have := (Nat.mul_le_mul_left q (show a.val+1 ≤ blocks s q from a.isLt)).trans
    (Nat.mul_div_le (s+q-1) q)
  rw [Nat.mul_succ] at this
  omega

theorem left_describe (hs : q ≤ s) (i : Label s p q) :
    (describe i).2.2.2.1.val = i.2.2.1.val + q*i.1.1.val := by
  simp only [describe,ZMod.val_natCast,Nat.mod_eq_of_lt (address_lt hs i.1.1 i.2.2.1)]

theorem right_describe (hs : q ≤ s) (i : Label s p q) :
    (describe i).2.2.2.2.val = i.2.2.2.val + q*i.1.2.val := by
  simp only [describe,ZMod.val_natCast,Nat.mod_eq_of_lt (address_lt hs i.1.2 i.2.2.2)]

theorem reads_describe (hs : q ≤ s) (i : Label s p q) (w : Shift s) :
    (bit w.1 (describe i).2.2.2.1.val, bit w.2 (describe i).2.2.2.2.val) =
      (readX i w.1, readY i w.2) := by
  rw [left_describe hs, right_describe hs]
  rfl

def Header.coefficient (v : Header s) : ℝ :=
  (if v.2.1.1 then (if v.2.1.2 then (-1:ℝ) else 1) else 0) / 2^v.2.2.1.val

theorem coeff_describe (hp : 0 < p) (hs : p ≤ s) (i : Label s p q) :
    Header.coefficient (describe i) = coeff i := by
  rw [Header.coefficient, power_describe hp hs]
  rcases signs s p (offset i) i.2.1.val with h|h|h <;> simp [describe,h,coeff]

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
