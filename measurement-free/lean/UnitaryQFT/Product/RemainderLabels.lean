import UnitaryQFT.Product.ChunkWiring
import LinearQFT.Fourier.Digits

/-! The small correction from Appendix G. A label consists of two chunk
numbers, a series index and two bit positions. Index zero is used for
a term omitted by the cyclic circuit. Positive indices subtract the
excess from replacing the dyadic denominator by the cyclic modulus.
The bit convention automatically pads the final chunk with zeros. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Finset LinearQFT

def steps (s p : ℕ) := (2*s+p-1)/p
def blocks (s q : ℕ) := (s+q-1)/q

abbrev Label (s p q : ℕ) :=
  (Fin (blocks s q) × Fin (blocks s q)) × Fin (steps s p + 1) × Fin q × Fin q

variable {s p q : ℕ}

def sign (s p a l : ℕ) : ℤ :=
  if s ≤ a then 0 else
  if s ≤ p+a then (if l = 0 then 0 else -1)
  else (if l = 0 then 1 else 0)

def shift (s p a l : ℕ) := s-a+p*l

def offset (i : Label s p q) := q*i.1.1.val + q*i.1.2.val

def exponent (i : Label s p q) :=
  shift s p (offset i) i.2.1.val - (i.2.2.1.val + i.2.2.2.val)

def coeff (i : Label s p q) : ℝ :=
  (sign s p (offset i) i.2.1.val : ℝ) / 2^exponent i

def readX (i : Label s p q) (x : Word s) : Bool :=
  bit x (i.2.2.1.val + q*i.1.1.val)

def readY (i : Label s p q) (y : Word s) : Bool :=
  bit y (i.2.2.2.val + q*i.1.2.val)

def approx (p q : ℕ) (w : Shift s) : ℝ :=
  ∑ i : Label s p q, coeff i * (if readX i w.1 then 1 else 0) *
    (if readY i w.2 then 1 else 0)

theorem signs (s p a l : ℕ) :
    sign s p a l = 0 ∨ sign s p a l = 1 ∨ sign s p a l = -1 := by
  unfold sign
  split_ifs <;> simp

theorem shift_min {a l : ℕ} (h : sign s p a l ≠ 0) : p ≤ shift s p a l := by
  unfold sign at h
  unfold shift
  split_ifs at h <;> first | contradiction | omega |
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by assumption))).trans
      (Nat.le_add_left _ _)

theorem steps_bound (s : ℕ) (hp : 0 < p) :
    2*s ≤ p * steps s p ∧ p * steps s p < 2*s + p := by
  have hh := Nat.lt_mul_div_succ (2*s+p-1) hp
  rw [Nat.mul_succ] at hh
  have he := Nat.mul_div_le (2*s+p-1) p
  unfold steps
  omega

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
