import UnitaryQFT.Small.Layout

/-! Each address has a unique owner, including at the boundary between two consecutive subwords. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Series Inner Voting.Sort
open scoped Real
variable {w h n t m s d a b K : ℕ}

local notation "D" => (14+2*t)
local notation "K₀" => (2^m)
set_option maxHeartbeats 1300000


theorem in_range {j : Fin n} {u : Word s} {L : ℕ} (he : L*n ≤ 256*w)
    (hh : 0 < L) (hw : 2^t = w) :
    inside ((↑(L*j.val),↑(L*(j.val+1))) : Window D) u ↔ u.val/L = j.val := by
  have ha := Nat.mul_le_mul_left L j.isLt.le
  have hb := Nat.mul_le_mul_left L (show j.val+1 ≤ n from j.isLt)
  have hc := width_room hw
  have hl : L*j.val < 2^D := by omega
  have hu : L*(j.val+1) < 2^D := by omega
  simp only [inside,hit,ZMod.val_natCast,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hu]
  rw [mul_comm L j.val,mul_comm L (j.val+1)]
  constructor
  · exact fun h => Nat.div_eq_of_lt_le h.1 h.2
  · intro h
    rw [←h,mul_comm _ L,mul_comm _ L]
    exact ⟨Nat.mul_div_le _ _,Nat.lt_mul_div_succ _ hh⟩

namespace Limits

variable (q : Split w h n t m)
include q

theorem words (j : Fin n) (x : Word t) :
    inside (limits w h t j.val).1 x ↔ x.val/h = j.val :=
  in_range (L:=h) (by rw [mul_comm h,q.total];omega) q.positive.1 q.bits

theorem digits (j : Fin n) (x : Word (logSize w+6)) :
    inside (limits w h t j.val).2.1 x ↔ x.val/(128*h) = j.val :=
  in_range (L:=128*h) (by rw [mul_assoc,mul_comm h,q.total];omega)
    (by have := q.positive.1;omega) q.bits

theorem below (j : Fin n) :
    (limits w h t j.val).2.2.1.val = lowCount w h j.val := by
  exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt
    (by have := width_room q.bits;unfold lowCount;omega))

theorem rest (j : Fin n) :
    (limits w h t j.val).2.2.2.val = 32*w-32*h*j.val :=
  (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (by have := width_room q.bits;omega))

theorem word_lt (x : Word t) : x.val/h < n :=
  (Nat.div_lt_iff_lt_mul q.positive.1).mpr
    ((ZMod.val_lt x).trans_eq (q.bits.trans q.total.symm))

theorem digit_lt (x : Word (logSize w+6)) : x.val < 128*w := by
  apply (ZMod.val_lt x).trans_eq
  rw [q.used.2.2,add_assoc,pow_add,q.bits];ring

theorem digit_div_lt (x : Word (logSize w+6)) : x.val/(128*h) < n := by
  apply (Nat.div_lt_iff_lt_mul (by have := q.positive.1;omega)).mpr
  rw [mul_left_comm n,q.total]
  exact digit_lt q x

end Limits

end Small

end UnitaryQFT.Preprocessing.Wired
