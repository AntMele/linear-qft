import UnitaryQFT.Fast.Pointwise

/-! The transform inputs are base-2^b digits. The coefficients
after the inverse transform can exceed that base but never exceed
the range of a residue. A binary tree of additions propagates the
carries when the coefficients are reassembled. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}


def sumAt (b m : ℕ) (f : Words) := ∑ i ∈ range m, f i * 2^(b*i)

def segment (f : Words) (m i : ℕ) := f (m+i)

def append (m : ℕ) (f g : Words) (i : ℕ) :=
  if i < m then f i else g (i-m)

theorem split (b m : ℕ) (f : Words) :
    sumAt b (2*m) f = sumAt b m f + sumAt b m (segment f m) * 2^(b*m) := by
  rw [two_mul,sumAt,sum_range_add,sumAt,sumAt,sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add,pow_add,segment]
  ring

theorem append_sum (b m : ℕ) (f g : Words) :
    sumAt b (2*m) (append m f g) = sumAt b m f + sumAt b m g * 2^(b*m) := by
  rw [split]
  have he : sumAt b m (append m f g) = sumAt b m f := by
    refine sum_congr rfl fun i hi => ?_
    simp [append,mem_range.mp hi]
  rw [he]
  have hs : segment (append m f g) m = g := by funext i; simp [segment,append]
  rw [hs]

theorem conv_product (b m : ℕ) (f g : Words) :
    sumAt b (2*m) (conv m f g) = sumAt b m f * sumAt b m g := by
  unfold sumAt conv
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_eq_single (j+l)]
  · rw [if_pos rfl,mul_add,pow_add]
    ring
  · intro i _ hi
    rw [if_neg (Ne.symm hi),zero_mul]
  · intro h
    have := mem_range.mp hj
    have := mem_range.mp hl
    exact (h (mem_range.mpr (by omega))).elim

def Bounded (f : Words) (m b : ℕ) := ∀ i < m, f i ≤ 2^b

theorem conv_bound {f g : Words} (hf : Bounded f (2^n) b) (hg : Bounded g (2^n) b)
    (hn : n ≤ b) (i : ℕ) : conv (2^n) f g i ≤ 2^(4*b) := by
  calc
    _ ≤ ∑ _ ∈ range (2^n), ∑ _ ∈ range (2^n), 2^b*2^b := by
      refine sum_le_sum fun j hj => sum_le_sum fun l hl => ?_
      split
      · exact Nat.mul_le_mul (hf _ (mem_range.mp hj)) (hg _ (mem_range.mp hl))
      · exact Nat.zero_le _
    _ = 2^(n+(n+(b+b))) := by simp [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem sum_bound {f : Words} (h : Bounded f (2^n) k) (b : ℕ) :
    sumAt b (2^n) f ≤ 2^(n+k+b*2^n) := by
  calc
    _ ≤ ∑ _ ∈ range (2^n), 2^k * 2^(b*2^n) := by
      exact sum_le_sum fun i hi => Nat.mul_le_mul (h i (mem_range.mp hi))
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (mem_range.mp hi).le))
    _ = _ := by simp [pow_add,mul_assoc]

end UnitaryQFT.Preprocessing.Fast
