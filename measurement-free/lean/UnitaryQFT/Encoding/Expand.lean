import UnitaryQFT.Encoding.SparseWords
import UnitaryQFT.Encoding.Rows

/-! Reindexing the signed sum by the mask and its prescribed bits. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {J O K : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] {a s t : ℕ}

theorem finite_index (hs : s ≤ 2^a) (F : ℕ → ℂ) :
    (∑ j : Fin (2^a) with j.val < s, F j.val) = ∑ j ∈ range s, F j := by
  rw [sum_filter,Fin.sum_univ_eq_sum_range (fun j => if j < s then F j else 0),← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  omega

theorem terms_sum (hs : s ≤ 2^a) (t : ℕ) (rows : Finset J → Finset J)
    (F : ℕ → Finset J → Finset J → Finset K → Finset K → ℂ) :
    (∑ b ∈ terms a s t rows K, F b.1.val b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2) =
      ∑ j ∈ range s, ∑ S ∈ supports t J, ∑ T ∈ small t (rows S),
        ∑ U ∈ small t (univ : Finset K), ∑ I ∈ U.powerset, F j S T U I := by
  have he {A : Type} [Fintype A] [DecidableEq A] (T : Finset A) :
      T.powerset = univ.filter (fun S => S ⊆ T) := by ext; simp
  rw [← finite_index hs]
  simp only [terms,Term,sum_filter,Fintype.sum_prod_type,small,supports,
    Finset.subset_univ,if_true,he,ite_and,ite_sum_zero]

def PivotMean (C P : Matrix O J ℤ) (rows : Finset J → Finset J)
    (change : Finset J → Finset J → (O → Bool) → O → Bool) : Prop :=
  ∀ S T, T ⊆ rows S → ∀ F : (O → Bool) → ℂ,
    (∑ w, F (change S T w)) =
       2^(rows S).card * ∑ w with marked C P rows S w = T, F w

variable {C P : Matrix O J ℤ} {rows : Finset J → Finset J}
  {change : Finset J → Finset J → (O → Bool) → O → Bool}

theorem pivot_sum (hp : PivotMean C P rows change) (t : ℕ) (S : Finset J)
    (F : (O → Bool) → ℂ) :
    (∑ T ∈ small t (rows S), (∑ w, F (change S T w)) / 2^(rows S).card) =
      ∑ w, if (marked C P rows S w).card ≤ t then F w else 0 := by
  have he (T : Finset J) (hT : T ∈ small t (rows S)) :
      (∑ w, F (change S T w)) / 2^(rows S).card = ∑ w with marked C P rows S w = T, F w := by
    rw [hp S T (mem_powerset.mp (mem_filter.mp hT).1) F]
    field_simp
  rw [sum_congr rfl he]
  simp_rw [sum_filter (p := fun w => marked C P rows S w = _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have hh : marked C P rows S w ⊆ rows S := inter_subset_right
  simp [small,hh]

theorem masks_sum (hp : PivotMean C P rows change) (t : ℕ)
    (F : Finset J → (O → Bool) → ℂ) :
    (∑ S ∈ supports t J, ∑ T ∈ small t (rows S),
      (∑ w, F S (change S T w)) / 2^(rows S).card) =
      ∑ w, ∑ S ∈ adm C P rows t w, F S w := by
  simp_rw [pivot_sum hp]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have he : adm C P rows t w =
      (supports t J).filter (fun S => (marked C P rows S w).card ≤ t) := by
    ext S
    simp only [adm,masks,supports,marked,mem_filter,and_assoc]
  rw [he,sum_filter]

end UnitaryQFT.Encoding.Sparse
