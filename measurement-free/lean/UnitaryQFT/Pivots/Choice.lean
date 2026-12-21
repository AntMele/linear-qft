import UnitaryQFT.Pivots.Flip
import UnitaryQFT.Encoding.ExpandBatch

/-! The first active bit in each occupied row has odd coefficient there and zero reverse coefficient on all occupied rows. Flipping these bits realizes the required conditional mean. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l : ℕ}

namespace Route

variable (p : Route O J d)

open scoped symmDiff

variable (v : (J → Bool) → O → Bool) (C : Matrix O J ℤ)

def rows (S : Finset J) := (activeSet (v (bitSet S))).image p.send

def Good : Prop :=
  ∀ S : Finset J, ∀ o, v (bitSet S) o = true →
    ¬(2:ℤ) ∣ (C *ᵥ plane 0 S) o ∧ ∀ j ∈ p.rows v S, C o j = 0

def pattern := marked C (repeatRows p.send) (p.rows v)

def change (S T : Finset J) (w : O → Bool) :=
  p.interchange (v (bitSet S)) (T ∆ p.pattern v C S w) w

theorem flip_one (h : p.Good v C) (S : Finset J) (o : O)
    (ho : p.first (v (bitSet S)) o = true) (w : O → Bool) :
    p.pattern v C S (Encoding.flip o w) = {p.send o} ∆ p.pattern v C S w := by
  have he := ((p.first_iff _ _).mp ho).1
  obtain ⟨hodd,hc⟩ := h S o he
  have hi : p.send o ∈ p.rows v S := mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ _,he⟩)
  ext j
  by_cases hj : j ∈ p.rows v S
  · simp only [pattern,marked,mem_inter,mem_symmDiff,mem_singleton,mem_filter,supp,mem_univ,
      true_and,hj,and_true,transpose_sub,random_transpose,sub_mulVec,Pi.sub_apply,pow_one,
      random_flip,hc j hj,zero_mul,mul_zero,add_zero]
    by_cases hji : j = p.send o
    · subst j
      cases hw : w o <;> simp [repeatRows] <;> omega
    · simp [repeatRows,hji,Ne.symm hji]
  · have hji : j ≠ p.send o := fun e => hj (e.symm ▸ hi)
    simp [pattern,marked,mem_symmDiff,hj,hji]

theorem conditional_mean (h : p.Good v C) :
    PivotMean C (repeatRows p.send) (p.rows v) (p.change v C) := by
  intro S T ht F
  exact pivot_sum_exact (R:=p.rows v S) (p:=p.pattern v C S) (fun _ => inter_subset_right)
    (e:=p.interchange (v (bitSet S)))
    (fun U hU => p.interchanges _ _ (p.flip_one v C h S) U hU) T ht F

end Route

end Pivots

end UnitaryQFT.Preprocessing.Wired
