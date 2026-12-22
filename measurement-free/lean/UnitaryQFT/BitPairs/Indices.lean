import UnitaryQFT.Quantum.BitExpansion
import UnitaryQFT.Aligned.Ready

/-! Number an output bit from the right and an input bit from the left. The first omitted bit lies one word and a half beyond the start of the output word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace BitPairs

open Taylor
variable {p q r a b s t i j w n G F H P d m u k N : ℕ}


def skipped (q i z : ℕ) := decide (q*(i/q)+q+q/2 ≤ z)
def exponent (i z : ℕ) := z+1-i

theorem gap (hq : 0 < q) (h : skipped q i j = true) :
    i < j ∧ q/2+2 ≤ exponent i j := by
  have he := Nat.mod_add_div i q
  have hr := Nat.mod_lt i hq
  simp only [skipped,decide_eq_true_eq] at h
  unfold exponent
  omega

theorem criterion (he : q/2+q/2=q) (hq : 0 < q) (ht : t < q) :
    q*d+q+q/2+t < q*r ↔ d+2 ≤ r ∧ t < omittedWidth q r d := by
  rcases lt_trichotomy (d+2) r with h|h|h
  · have hh := Nat.mul_le_mul_left q h
    change q*((d+2)+1) ≤ _ at hh
    simp only [mul_add,mul_one] at hh
    rw [omittedWidth,if_pos h]
    omega
  · subst r
    rw [mul_add,omittedWidth,if_neg (by omega)]
    omega
  · have hh := Nat.mul_le_mul_left q (show r ≤ d+1 by omega)
    rw [mul_add,mul_one] at hh
    omega

def right (j : PairIndex q r) := q*j.1.1.val+j.2.2.val
def output (j : PairIndex q r) := q*j.1.2.val+j.2.1.val
def positions (j : PairIndex q r) := (output j,q*r-1-right j)

theorem below (ha : a < r) (ht : t < q) : q*a+t < q*r := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left q ha)
  rw [Nat.mul_succ];omega

theorem narrow (j : PairIndex q r) : j.2.2.val < q := by
  have := j.2.2.isLt
  unfold omittedWidth at this
  split at this <;> omega

theorem bounds (j : PairIndex q r) : output j < q*r ∧ right j < q*r :=
  ⟨below j.1.2.isLt j.2.1.isLt,below j.1.1.isLt (narrow j)⟩

theorem divide (ht : t < q) : (q*a+t)/q = a := by
  rw [add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < q),Nat.div_eq_of_lt ht,zero_add]

theorem modulo (ht : t < q) : (q*a+t)%q = t := by
  rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

theorem skipped_iff (he : q/2+q/2=q) (hq : 0 < q) (hs : s < q) (ht : t < q)
    (hx : q*a+t < q*r) :
    skipped q (q*b+s) (q*r-1-(q*a+t)) = true ↔ a+b+2 ≤ r ∧ t < omittedWidth q r (a+b) := by
  rw [skipped,decide_eq_true_eq,divide hs,←criterion he hq ht,mul_add]
  omega

theorem included (he : q/2+q/2=q) (hq : 0 < q) (j : PairIndex q r) :
    skipped q (output j) (q*r-1-right j) = true ↔ j.1.1.val+j.1.2.val+2 ≤ r := by
  rw [output,right,skipped_iff he hq j.2.1.isLt (narrow j) (bounds j).2]
  exact and_iff_left j.2.2.isLt

end BitPairs

end UnitaryQFT.Preprocessing.Wired
