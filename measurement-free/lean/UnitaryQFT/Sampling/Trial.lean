import UnitaryQFT.Sampling.Degrees

/-! The same array of K slots serves all orders of the series. Terms of order above K contribute zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Sampling

open Digits Inverse Calibration Recenter Reciprocal
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}

abbrev Buffers (K p : ℕ) := Choices K p × Rows K p
abbrev Positive (K p : ℕ) := Word p × Buffers K p
abbrev Draw (K p : ℕ) := Word 6 × Positive K p

open scoped Classical

noncomputable def givenOrder (t : Digits.Data) (s m k : ℕ) (z : Buffers K p) : ℂ :=
  if hk : k ≤ K then
    if validIndices m (front hk z.1) then givenIndices t s hk z.2 else 0
  else 0

theorem order_avg (hp : 0 < p) (hk : 0 < k) (hK : K*p ≤ 2*2^p) (hm : m ≤ 2^p) :
    avg (givenOrder t s m k (K:=K) (p:=p)) =
      if k ≤ K then 63*2^p*batch t s p K m k else 0 := by
  by_cases he : k ≤ K
  · have hh (z : Choices K p) :
        avg (fun y : Rows K p => givenOrder t s m k (z,y)) =
          if validIndices m (front he z) then 63*2^(p+p*k)*poly t s p K k else 0 := by
      by_cases hj : validIndices m (front he z)
      · simpa only [givenOrder,dif_pos he,if_pos hj] using
          row_avg (t:=t) (s:=s) hp hk hK he
      · simp [givenOrder,he,hj,avg_constant]
    rw [avg_pairs,if_pos he]
    simp only [hh]
    let x := 63*2^(p+p*k)*poly t s p K k
    rw [average_front he (fun z => if validIndices m z then x else 0),
      index_avg hm k x,Reciprocal.batch,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    unfold x
    rw [pow_add]
    field_simp
  · unfold givenOrder
    simp [he,avg_constant]

noncomputable def positive (t : Digits.Data) (s m : ℕ) (x : Positive K p) :=
  givenOrder t s m (x.1.val+1) x.2

noncomputable def trial (t : Digits.Data) (s m : ℕ) (x : Draw K p) : ℂ :=
  if x.1 = 0 then positive t s m x.2 else 1

theorem positive_avg (hp : 0 < p) (hK : K*p ≤ 2*2^p) (hm : m ≤ 2^p) (hk : K ≤ 2^p) :
    avg (positive t s m (K:=K) (p:=p)) =
      63*∑ i ∈ range K, batch t s p K m (i+1) := by
  rw [avg_pairs]
  simp only [positive,order_avg hp (Nat.succ_pos _) hK hm]
  rw [avg_words, Series.Parts.word_sum (fun i =>
    if i+1 ≤ K then 63*2^p*batch t s p K m (i+1) else 0),←sum_filter]
  have hs : (range (2^p)).filter (fun i => i+1 ≤ K) = range K := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [hs,←mul_sum]
  field_simp

theorem expectation (hp : 0 < p) (hK : K*p ≤ 2*2^p) (hm : m ≤ 2^p) (hk : K ≤ 2^p) :
    avg (trial t s m (K:=K) (p:=p)) = 63/64*approximation t s p K m := by
  have hh (i : Word 6) :
      avg (fun y : Positive K p => trial t s m (i,y)) =
        if i = 0 then avg (positive t s m (K:=K) (p:=p)) else 1 := by
    by_cases hi : i = 0 <;> simp [trial,hi,avg_constant]
  rw [avg_pairs]
  simp only [hh]
  rw [toss,positive_avg hp hK hm hk,Reciprocal.approximation]
  ring

end Sampling

end UnitaryQFT.Preprocessing.Wired
