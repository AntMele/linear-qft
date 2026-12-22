import UnitaryQFT.Crossing.Prefix

/-! The active prefix contains the same number of indices, payments and kernel pairs. Every unused word averages to one. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


abbrev ListOf (K p q : ℕ) := Reciprocal.Choices K p × Tickets K p q

def cut (h : k ≤ K) (z : Tickets K p q) : Tickets k p q := (front h z.1,front h z.2)

noncomputable section
open scoped Classical
open Reciprocal

def piece (m k : ℕ) (z : ListOf K p q) : ℂ :=
  if hk : k ≤ K then if validIndices m (front hk z.1) then sample K (cut hk z.2) else 0 else 0

theorem tickets_avg (h : Ready p q) (hk : 0 < k) (hc : k ≤ K) :
    avg (fun z : Tickets K p q => sample K (cut hc z)) =
      2^(p+6)*avg (kept (k:=k) (p:=p) (q:=q) K) := by
  rw [←sample_avg h hk,avg_pairs,avg_pairs (sample _)]
  simp only [cut]
  have he (u : Fin k → Word q) := average_front hc (fun v : Rows k p q => sample K (u,v))
  simp only [he]
  exact average_front hc (fun u => avg (fun v : Rows k p q => sample K (u,v)))

theorem piece_avg (h : Ready p q) (hm : m ≤ 2^p) (hk : 0 < k) (K : ℕ) :
    avg (piece (p:=p) (q:=q) (K:=K) m k) =
      if k ≤ K then 2^(p+6)*orderTerm p q m K k else 0 := by
  by_cases hc : k ≤ K
  · let t := 2^(p+6)*avg (kept (k:=k) (p:=p) (q:=q) K)
    have he (u : Choices K p) :
        avg (fun v : Tickets K p q => piece m k (u,v)) =
        if validIndices m (front hc u) then t else 0 := by
      by_cases hv : validIndices m (front hc u)
      · simpa only [piece,dif_pos hc,if_pos hv] using tickets_avg h hk hc
      · simp [piece,hc,hv,avg_constant]
    rw [avg_pairs,if_pos hc]
    simp only [he]
    rw [average_front hc (fun u => if validIndices m u then t else 0),
        index_avg hm k t,orderTerm]
    unfold t
    rw [←mul_sum,mul_div_assoc]
  · unfold piece
    simp [hc,avg_constant]

abbrev Tape (K p q : ℕ) := Word 6 × Word 6 × Word p × ListOf K p q

def trial (m : ℕ) (x : Tape K p q) : ℂ :=
  if x.1 = 0 then if x.2.1 = 0 then 0 else piece m (x.2.2.1.val+1) x.2.2.2 else 1

theorem positive_avg (h : Ready p q) (ht : Budget p K) (hm : m ≤ 2^p) :
    avg (fun v : Word p × ListOf K p q => piece m (v.1.val+1) v.2) =
      64 * ∑ i ∈ range K, orderTerm p q m K (i+1) := by
  rw [avg_pairs]
  simp only [piece_avg h hm (Nat.succ_pos _)]
  rw [full_avg (fun j => if j+1 ≤ K then 2^(p+6)*orderTerm p q m K (j+1) else 0),
    ←sum_filter]
  have hs : (range (2^p)).filter (fun i => i+1 ≤ K) = range K := by
    ext i
    simp only [mem_filter,mem_range]
    have := ht.limit
    omega
  rw [hs,←mul_sum,pow_add]
  field_simp
  ring
end

end Crossing

end UnitaryQFT.Preprocessing.Wired
