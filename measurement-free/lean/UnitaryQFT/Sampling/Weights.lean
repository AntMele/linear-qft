import UnitaryQFT.Sampling.Prefix

/-! We charge only the indices, degrees and digits read from active slots. The count excludes the bits used in the test itself. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sampling

open Digits Inverse Calibration Recenter Reciprocal
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

def coins (p k n : ℕ) := p + p*k + p*k + (p+2)*n
def needed (p k n h : ℕ) := amount p n + h - (coins p k n + 6)
def reserve (p : ℕ) := 2^(7+p)

theorem enough (hp : 0 < p) (hk : 0 < k) (hn : k ≤ n) (h : ℕ) :
    needed p k n h + 6 + coins p k n = amount p n + h := by
  have ha := Nat.mul_le_mul_left p hn
  have hb : n ≤ p*n := Nat.le_mul_of_pos_left _ hp
  have hc : p ≤ p*k := Nat.le_mul_of_pos_right _ hk
  unfold needed coins amount
  rw [mul_left_comm p 32,add_mul]
  omega

theorem sufficient (hK : K*p ≤ 2*2^p) (hn : n ≤ K) (hh : v ≤ 2^p) :
    needed p k n v < reserve p := by
  have hw := (Nat.mul_le_mul_right p hn).trans hK
  unfold needed reserve amount
  rw [pow_add,mul_left_comm p 32,mul_comm p n]
  have : 0 < 2^p := by positivity
  omega

theorem compensate (z : ℂ) (hp : 0 < p) (hk : 0 < k) (hn : k ≤ n) (h : ℕ) :
    (63:ℂ)*z/2^(needed p k n h+6) = 63*2^(coins p k n)*(z/2^h)/2^(amount p n) := by
  have he : (2:ℂ)^(needed p k n h+6)*2^(coins p k n) = 2^(amount p n)*2^h := by
    rw [←pow_add,←pow_add,enough hp hk hn]
  field_simp
  linear_combination -z*he

open scoped Classical

def accepts (t : Digits.Data) (s : ℕ) (j : Choices k p) (u : Positions n p) (v : Test w) :=
  (places u ≤ 2^p ∧ matchesAll t s j u) ∧ passed (needed p k n (places u)) v

noncomputable def sample (t : Digits.Data) (s : ℕ) (j : Choices k p) (u : Positions n p)
    (v : Test w) : ℂ :=
  if accepts t s j u v then Complex.I^(turns u) else 0

theorem sample_avg (hp : 0 < p) (hk : 0 < k) (hn : k ≤ n)
    (hK : K*p ≤ 2*2^p) (hu : n ≤ K) (j : Choices k p) (u : Positions n p) :
    avg (fun v : Test (reserve p) => sample t s j u v) =
      63*2^(coins p k n)*clipped t s j u/2^(amount p n) := by
  by_cases hv : places u ≤ 2^p ∧ matchesAll t s j u
  · simp only [sample,accepts,hv,true_and,clipped,Reciprocal.weight]
    rw [test_avg (sufficient (k:=k) hK hu hv.1).le]
    exact compensate _ hp hk hn _
  · simp only [sample,accepts,hv,false_and,ite_false,avg_constant,clipped,Reciprocal.weight]
    by_cases ha : places u ≤ 2^p
    · simp [ha,show ¬matchesAll t s j u from fun h => hv ⟨ha,h⟩]
    · simp [ha]

end Sampling

end UnitaryQFT.Preprocessing.Wired
