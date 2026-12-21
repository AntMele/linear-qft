import UnitaryQFT.Fast.Transform

/-! A second forward transform recovers the convolution in reverse
order, multiplied by its length. Both inputs are padded with zeros
so that the cyclic convolution agrees with the ordinary one. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}

open Residue

def pad (m : ℕ) (f : Words) (i : ℕ) := if i < m then f i else 0
def embed (k m : ℕ) (f : Words) : Signal k := fun i => pad m f i

def conv (m : ℕ) (f g : Words) (i : ℕ) :=
  ∑ j ∈ range m, ∑ l ∈ range m, if j+l = i then f j * g l else 0

def spectrum (k n d : ℕ) (f g : Words) : Signal k :=
  fun i => DFT k (n+1) d (embed k (2^n) f) i *
           DFT k (n+1) d (embed k (2^n) g) i

theorem padded (k n d : ℕ) (f : Words) (i : ℕ) :
    DFT k (n+1) d (embed k (2^n) f) i =
      ∑ j ∈ range (2^n), (f j:R k) * (root k d ^ i)^j := by
  rw [DFT,pow_succ',two_mul,sum_range_add]
  have hz : (∑ j ∈ range (2^n), embed k (2^n) f (2^n+j) * (root k d ^ i)^(2^n+j)) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    simp [embed,pad]
  rw [hz,add_zero]
  exact sum_congr rfl fun j hj => by simp [embed,pad,mem_range.mp hj]

theorem back (h : 2^n*d = 2*k) (x : Signal k) (i : ℕ) :
    DFT k n d x (i%2^n) = DFT k n d x i := by
  unfold DFT
  rw [congruent (full h)]

theorem index_test {i j m : ℕ} (hj : j < m) (hi : i < m) :
    m ∣ j + (m-i) ↔ j = i := by
  constructor
  · intro hd
    have hh := Nat.le_of_dvd (by omega) hd
    obtain ⟨l,hl⟩ := hd
    have hl' : l < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left m h
      omega
    interval_cases l <;> simp_all
    omega
  · rintro rfl
    rw [Nat.add_sub_of_le hi.le]

theorem orthogonal_at (h : 2^n*d = 2*k) (z : R k) {i j : ℕ} (hj : j < 2^n) (hi : i < 2^n) :
    (∑ r ∈ range (2^n), z * (root k d ^ r)^j * (root k d ^ (2^n-i))^r) =
      ((2^n:ℕ):R k) * (if j=i then z else 0) := by
  have he (r : ℕ) : (root k d ^ r)^j = (root k d ^ j)^r := by
    rw [←pow_mul,mul_comm,pow_mul]
  simp only [he,mul_assoc,←mul_pow,←pow_add]
  rw [←mul_sum,orthogonal h]
  simp only [index_test hj hi]
  split <;> ring

theorem inverse_product (h : 2^(n+1)*d = 2*k)
    (f g : Words) {i : ℕ} (hi : i < 2^(n+1)) :
    DFT k (n+1) d (spectrum k n d f g) ((2^(n+1)-i)%2^(n+1)) =
      ((2^(n+1):ℕ):R k) * conv (2^n) f g i := by
  rw [back h,DFT]
  simp only [spectrum,padded,sum_mul,mul_sum]
  rw [sum_comm]
  unfold conv
  conv => rhs; rw [sum_comm]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have h₀ : j+l < 2^(n+1) := by rw [pow_succ']; have := mem_range.mp hj; have := mem_range.mp hl; omega
  have hx := orthogonal_at h ((f l:R k)*g j) (by rw [add_comm]; exact h₀ : l+j < 2^(n+1)) hi
  push_cast at hx
  refine Eq.trans ?_ hx
  refine sum_congr rfl fun r _ => ?_
  rw [pow_add _ l j]
  ring

end UnitaryQFT.Preprocessing.Fast
