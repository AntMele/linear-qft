import UnitaryQFT.Pivots.Triple
import UnitaryQFT.Pivots.Binary

/-! We keep only the nonzero encoder outputs of the first occupied group. They all point to the following group. -/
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


noncomputable section

def eligible (A : Matrix O (Encoding.Group R) ℤ) (x : Groups R → Bool) (o : ThreeRows O) :=
  groupBits x (tri O o).1 && binaryOutput (allGroups A) x o

variable (A : Matrix O (Encoding.Group R) ℤ) (S : Finset (Groups R))

theorem eligible_iff (i : Fin 3) (o : O) :
    eligible A (bitSet S) (sendRow i o) = true ↔ i = firstGroup S ∧ o ∈ hits A S := by
  have he : (allGroups A *ᵥ plane 0 S) (sendRow i o) = (Encoding.part A i *ᵥ plane 0 S) o := by
    simp only [mulVec,contribution]
  simp only [eligible,tri_send,Bool.and_eq_true,groupBits_eq,decide_eq_true_eq,
    binaryOutput,activeSet_bits,bitSet,mem_supp,he,part_apply,hits]
  exact and_congr_right (fun h => by rw [h])

theorem eligible_image :
    activeSet (eligible A (bitSet S)) = (hits A S).image (sendRow (firstGroup S)) := by
  ext u
  obtain ⟨⟨i,o⟩,rfl⟩ := (tri O).symm.surjective u
  change sendRow i o ∈ _ ↔ sendRow i o ∈ _
  rw [activeSet,mem_filter,eligible_iff,mem_image]
  constructor
  · rintro ⟨_,rfl,h⟩; exact ⟨o,h,rfl⟩
  · rintro ⟨v,hv,he⟩
    rw [← (tri O).injective.eq_iff,tri_send,tri_send,Prod.mk.injEq] at he
    exact ⟨mem_univ _,he.1.symm,he.2 ▸ hv⟩

variable (p : Route O R d)

theorem rows_eq :
    p.tripled.rows (eligible A) S =
      ((hits A S).image p.send).image (nextRow (firstGroup S)) := by
  simp only [Route.rows,eligible_image,image_image,Route.tripled]
  congr 1
  funext o
  exact tri_next _ _ _

theorem on_bottom (j : Groups R) (h : j ∈ p.tripled.rows (eligible A) S) :
    j.2.1 = true := by
  rw [rows_eq] at h
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  rfl

theorem valid_pivots : p.tripled.Good (eligible A) (allGroups A) := by
  intro T o ho
  have hi := (Bool.and_eq_true ..).mp ho
  constructor
  · have hb := hi.2
    simpa [binaryOutput,bitSet,activeSet_bits] using hb
  · intro j hj
    rw [rows_eq] at hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    have hu : o ∈ activeSet (eligible A (bitSet T)) := mem_filter.mpr ⟨mem_univ _,ho⟩
    rw [eligible_image] at hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    exact next_zero _ _ _ _

end

end Pivots

end UnitaryQFT.Preprocessing.Wired
