import UnitaryQFT.Classical.DyadicRun

/-! Fast integer arithmetic for Appendix M. Modulo 2^k+1, the high
part of a product is subtracted from the low part. Multiplication by
a power of two therefore needs only shifts, additions and comparisons.
The residue ring is used in the proof. The code works on bit strings. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}

abbrev R (k : ℕ) := ZMod (2^k+1)

def Holds (k x : ℕ) (u : R k) := x ≤ 2^k ∧ (x:R k) = u

namespace Residue

def plus (k x y : ℕ) :=
  if x+y ≤ 2^k then x+y else x+y-(2^k+1)

def neg (k x : ℕ) := if x = 0 then 0 else 2^k+1-x

def reduce (k x : ℕ) :=
  plus k (x &&& (2^k-1)) (neg k (x >>> k))

def slide (k x t : ℕ) :=
  if t ≤ k then reduce k (x <<< t)
  else neg k (reduce k (x <<< (t-k)))

theorem radix (k : ℕ) : (2:R k)^k = -1 := by
  have he := ZMod.natCast_self (2^k+1)
  push_cast at he
  exact eq_neg_of_add_eq_zero_left he

theorem period (k : ℕ) : (2:R k)^(2*k) = 1 := by
  rw [two_mul,pow_add,radix]; ring

variable {x y : ℕ} {u v : R k}

theorem plus_correct (hx : Holds k x u) (hy : Holds k y v) :
    Holds k (plus k x y) (u+v) := by
  obtain ⟨hx,rfl⟩ := hx
  obtain ⟨hy,rfl⟩ := hy
  unfold plus
  split
  · exact ⟨by omega,Nat.cast_add ..⟩
  · refine ⟨by omega,?_⟩
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero,Nat.cast_add]

theorem neg_correct (hx : Holds k x u) :
    Holds k (neg k x) (-u) := by
  obtain ⟨hx,rfl⟩ := hx
  unfold neg
  split
  · subst x; simp [Holds]
  · refine ⟨by omega,?_⟩
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub]

theorem reduce_correct (hx : x ≤ 2^k*2^k) :
    Holds k (reduce k x) (x:R k) := by
  rw [reduce,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have h₀ : Holds k (x%2^k) _ := ⟨(Nat.mod_lt _ (by positivity)).le,rfl⟩
  have h₁ : Holds k (x/2^k) _ := ⟨Nat.div_le_of_le_mul hx,rfl⟩
  have he := congrArg (fun v : ℕ => (v : R k)) (Nat.div_add_mod x (2^k))
  push_cast at he
  rw [radix,neg_one_mul,add_comm] at he
  exact he ▸ plus_correct h₀ (neg_correct h₁)

theorem shift_correct (hx : Holds k x u) (ht : t ≤ k) :
    Holds k (reduce k (x <<< t)) (u*2^t) := by
  obtain ⟨hx,rfl⟩ := hx
  rw [Nat.shiftLeft_eq]
  have he := reduce_correct (Nat.mul_le_mul hx (Nat.pow_le_pow_right (by decide) ht))
  push_cast at he
  exact he

theorem slide_correct (hx : Holds k x u) (ht : t ≤ 2*k) :
    Holds k (slide k x t) (u*2^t) := by
  unfold slide
  split
  · exact shift_correct hx (by omega)
  · have he := neg_correct (shift_correct hx (by omega : t-k ≤ k))
    rw [show (2:R k)^t = -(2^(t-k)) by
      conv => lhs; rw [←Nat.add_sub_of_le (by omega : k ≤ t),pow_add,radix,neg_one_mul]]
    rw [mul_neg]
    exact he

theorem unique (hx : Holds k x u) (hy : Holds k y u) : x = y := by
  have he := congrArg ZMod.val (hx.2.trans hy.2.symm)
  rw [ZMod.val_natCast_of_lt (Nat.lt_succ_of_le hx.1),
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_le hy.1)] at he
  exact he

end Residue
end UnitaryQFT.Preprocessing.Fast
