import UnitaryQFT.Encoding.ExpandPayload

/-! Summing the payloads first over the tolerant sets, then over
the prescribed bits, then over the masks and the bit levels. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {J O K : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] {a s t : ℕ}
    {C P : Matrix O J ℤ} {rows : Finset J → Finset J} {change : Change J O}

theorem pick_masks (hp : PivotMean C P rows change) (E : Matrix K J ℤ) (t : ℕ)
    (F : Payload J O K s → ℂ) {j : ℕ} (hj : j < s) :
    (∑ S ∈ supports t J, ∑ T ∈ small t (rows S),
      ∑ U ∈ small t (univ : Finset K), ∑ I ∈ U.powerset,
        (∑ z : RawShift J O K s, evalSign F (pick E change j S T U I z)) / 2^(rows S).card) =
      ∑ w, ∑ r, ∑ S ∈ adm C P rows t w, -(projValue E t F j S w r) * volume s K := by
  simp_rw [← sum_div, pick_sum E change t F hj]
  have hc := masks_sum hp t (fun S w => ∑ r, -(projValue E t F j S w r) * volume s K)
  simp only [← sum_div] at hc
  rw [hc]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pick_total (hp : PivotMean C P rows change) (E : Matrix K J ℤ) (t : ℕ)
    (F : Payload J O K s → ℂ) (hs : s ≤ 2^a) :
    (∑ b ∈ terms a s t rows K,
      (∑ z : RawShift J O K s, evalSign F (pick E change b.1.val b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 z)) /
        2^(rows b.2.1).card) =
      ∑ w, ∑ r, -(∑ j ∈ range s, ∑ S ∈ adm C P rows t w, projValue E t F j S w r) *
        volume s K := by
  rw [terms_sum hs t rows (fun j S T U I =>
    (∑ z : RawShift J O K s, evalSign F (pick E change j S T U I z)) / 2^(rows S).card)]
  rw [sum_congr rfl (fun j hj => pick_masks hp E t F (mem_range.mp hj)),sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  simp only [← sum_mul, sum_neg_distrib]

def rawSum (C P : Matrix O J ℤ) (rows : Finset J → Finset J) (E : Matrix K J ℤ)
    (t : ℕ) (F : Payload J O K s → ℂ) :=
  ∑ w, ∑ r, (F ((r,w),0) - ∑ j ∈ range s, ∑ S ∈ adm C P rows t w, projValue E t F j S w r)

theorem payload_sum (hp : PivotMean C P rows change) (E : Matrix K J ℤ) (t : ℕ)
    (F : Payload J O K s → ℂ) (hs : s ≤ 2^a) :
    let V := fun b : Option (Term a J J K) => ∑ z, evalSign F (payload E change s b z)
    V none + (∑ b ∈ terms a s t rows K, V (some b) / 2^(rows b.2.1).card) =
      rawSum C P rows E t F * volume s K := by
  intro V
  have hm : V none = ∑ w, ∑ r : Encoding.V J s, F ((r,w),0) * volume s K := by
    unfold V
    have hu := Equiv.sum_comp (splitRawShift J O K s)
      (fun z => F ((z.2.1,z.1),0))
    simp only [payload,evalSign,sign,if_false,Bool.false_eq_true,one_mul]
    rw [hu]
    simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,Encoding.V,
      Fintype.card_fun,card_word,volume]
    simp [mul_comm]
  have hb (b : Term a J J K) :
      V (some b) = ∑ z : RawShift J O K s,
        evalSign F (pick E change b.1.val b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 z) :=
    Equiv.sum_comp (splitRawShift J O K s)
      (fun z => evalSign F (pick E change b.1.val b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 z))
  simp_rw [hm,hb]
  rw [pick_total hp E t F hs]
  simp only [rawSum,sum_add_distrib,← sum_mul, sum_neg_distrib, add_mul,sub_eq_add_neg,neg_mul]

end UnitaryQFT.Encoding.Sparse
