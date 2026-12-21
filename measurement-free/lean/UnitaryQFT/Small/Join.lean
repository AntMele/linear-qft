import UnitaryQFT.Small.Ranges
import UnitaryQFT.Small.Local

/-! Each requested bit is checked by one subword. Taking the conjunction therefore recovers the full condition, including the precision cutoff. -/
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


theorem pi_digit {i : ℕ} (hi : i < 128*w) : bit (piWord w) i = digitBit (π/4) i :=
  congrFun ((bitsEquiv _).apply_symm_apply (fun j => digitBit (π/4) j.val)) ⟨i,hi⟩

theorem at_owner {a : ℕ} (ha : a < n)
    (f : Fin n → Prop) (b : Prop) (hf : ∀ j : Fin n, a = j.val → (f j ↔ b)) :
    (∀ j : Fin n, a = j.val → f j) ↔ b := by
  constructor
  · intro h
    exact (hf ⟨a,ha⟩ rfl).mp (h ⟨a,ha⟩ rfl)
  · intro h i hi
    exact (hf i hi).mpr h

theorem row (q : Split w h n t m) (x y : Word w) (a b : Word t)
    (c : Word (logSize w+6)) (p : Prop) :
    (∀ j : Fin n,
      (inside (limits w h t j.val).1 a →
        b.val < (limits w h t j.val).2.2.1.val ∧ bit (portion h j.val x) (a.val%h) = true) ∧
      (inside (limits w h t j.val).1 b → bit (portion h j.val y) (b.val%h) = true) ∧
      (inside (limits w h t j.val).2.1 c →
        bit (portion (128*h) j.val (piWord w)) (c.val%(128*h)) = true) ∧ p) ↔
      (tailParts w h t).onBit (x,y) (a,b) = true ∧
        (digitBit (π/4) c.val = true ∧ p) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,q.positive.2.2⟩⟩
  simp only [Limits.words q,Limits.digits q,Limits.below q,forall_and,forall_const]
  simp only [tailParts,omits,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · apply at_owner (Limits.word_lt q a); intro j hj;rw [hj]
  · apply at_owner (Limits.word_lt q a); intro j hj;rw [selected_bit _ q.positive.1 hj]
  · apply at_owner (Limits.word_lt q b); intro j hj;rw [selected_bit _ q.positive.1 hj]
  · apply at_owner (Limits.digit_div_lt q c)
    intro j hj
    rw [selected_bit _ (by have := q.positive.1;omega : 0 < 128*h) hj,pi_digit (Limits.digit_lt q c)]

theorem screens (q : Split w h n t m) (v : Source w t m) :
    (∀ j : Fin n, ∀ i, screen (bundle (inputs h j.val (piWord w) v)) i) ↔
      (tailParts w h t).valid v.1 (v.2.2.1.val+1) v.2.2.2.1 := by
  simp only [screen,bundle,inputs,ask,peek,lefts,rights]
  rw [forall_comm]
  unfold Parts.valid Parts.active digitPass
  rw [←forall_and]
  apply forall_congr'
  intro i
  by_cases hh : i.val < v.2.2.1.val+1
  · simp only [hh,true_implies]
    exact row q v.1.1 v.1.2 (v.2.2.2.1.1 i).1 (v.2.2.2.1.1 i).2
      (v.2.2.2.1.2.1 i) _
  · simp [hh]

theorem joint (q : Split w h n t m) (v : Source w t m) :
    (∀ j : Fin n, runSlice (inputs h j.val (piWord w) v) = true) ↔
      (tailParts w h t).accepts v.1 m (v.2.2.1.val+1) v.2.2.2 := by
  haveI : Nonempty (Fin n) := ⟨⟨0,q.positive.2.2⟩⟩
  simp only [runSlice,decide_eq_true_eq,validSlice,forall_and]
  rw [screens q]
  refine and_congr Iff.rfl ?_
  simp only [inputs,allowed,Limits.rest q,forall_and,forall_const,debit_eq _ h,ask]
  rw [all_portions _ (by rw [mul_left_comm n,q.total] : n*(32*h) = 32*w)
    (by have := q.positive.1; omega)]
  rfl

end Small

end UnitaryQFT.Preprocessing.Wired
