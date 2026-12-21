import UnitaryQFT.Encoding.SparseDecoder

/-! The minus sign of a subtraction and the additional minus signs
from the tolerant projection. A position in I uses the identity and
thus ignores its entire random word. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {K : Type} [Fintype K] [DecidableEq K] {k : ℕ}

def kernel (I : Finset K) (q : K → ℤ) (z : V K k) :=
  ∏ i, if i ∈ I then (if z i = 0 then (1:ℂ) else 0) else Batch.weight (q i) (z i)

theorem slice_decomposition (S : Finset K) (q : K → ℤ) (z : V K k) :
    (∏ i, slice S q i (z i)) =
      ∑ I ∈ S.powerset, (-1:ℂ)^(S \ I).card * kernel I q z := by
  let f := fun i => if z i = 0 then (1:ℂ) else 0
  let g := fun i => Batch.weight (q i) (z i)
  have he : (∏ i, slice S q i (z i)) =
      (∏ i ∈ S, (f i + -g i)) * ∏ i ∈ Sᶜ, g i := by
    rw [← prod_mul_prod_compl S]
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun i hi => by simp [Batch.slice,f,g,hi,sub_eq_add_neg])
      (prod_congr rfl fun i hi => by simp [Batch.slice,g,mem_compl.mp hi])
  rw [he,prod_add f (fun i => -g i),sum_mul]
  apply sum_congr rfl
  intro I hI
  have hs := mem_powerset.mp hI
  let u := fun i => if i ∈ I then f i else g i
  have hu : kernel I q z =
      ((∏ i ∈ S \ I, g i) * ∏ i ∈ I, f i) * ∏ i ∈ Sᶜ, g i := by
    change (∏ i, u i) = _
    rw [← prod_mul_prod_compl S,← prod_sdiff hs]
    exact congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (prod_congr rfl fun i hi => by simp [u,(mem_sdiff.mp hi).2])
        (prod_congr rfl fun i hi => by simp [u,hi]))
      (prod_congr rfl fun i hi => by simp [u,mt (@hs i) (mem_compl.mp hi)])
  rw [hu,prod_neg]
  ring

def forceZero (I : Finset K) (u : V K k) : V K k :=
  fun i => if i ∈ I then 0 else u i

def factor (q : ℤ) (u : Word k) := χ ((-(q : Word k))*u)

theorem kernel_count (I : Finset K) (q : K → ℤ) (z : V K k) :
    (∑ u, if forceZero I u = z then ∏ i, factor (q i) (z i) else (0:ℂ)) =
      volume k K * kernel I q z := by
  let f := fun (i : K) (u : Word k) =>
    if (if i ∈ I then 0 else u) = z i then factor (q i) (z i) else 0
  have he (u : V K k) :
      (if forceZero I u = z then ∏ i, factor (q i) (z i) else (0:ℂ)) =
        ∏ i, f i (u i) := by
    simp only [f,Fintype.prod_ite_zero,funext_iff,forceZero]
  have hc (i : K) : ∑ u, f i u = (2:ℂ)^k *
      (if i ∈ I then (if z i = 0 then (1:ℂ) else 0) else Batch.weight (q i) (z i)) := by
    by_cases hi : i ∈ I
    · by_cases hz : z i = 0
      · simp [f,hi,hz,factor]
      · simp [f,hi,hz,Ne.symm hz]
    · simp [f,hi,Batch.weight,factor,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  simp only [hc,prod_mul_distrib,prod_const,card_univ,kernel,volume,Nat.cast_pow,Nat.cast_ofNat]

theorem kernel_mean (I : Finset K) (q : K → ℤ) (F : V K k → ℂ) :
    ∑ z, kernel I q z * F z =
      (∑ u : V K k, (∏ i, factor (q i) (forceZero I u i)) * F (forceZero I u)) / volume k K := by
  apply (eq_div_iff (by simp [volume])).mpr
  rw [mul_comm,mul_sum]
  simp_rw [← mul_assoc,← kernel_count,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

end UnitaryQFT.Encoding.Sparse
