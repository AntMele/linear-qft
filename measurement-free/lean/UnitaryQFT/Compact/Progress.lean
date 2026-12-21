import UnitaryQFT.Compact.Port

/-! The lossless expansion bound gives many outputs with just one sender. We charge each such output to the sender that retires in this round. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}


theorem unique_source {i j : Fin m} {l q : Fin d}
    (hi : first a x i l = true) (hj : x j = true) (he : a i l = a j q) : i = j := by
  obtain ⟨hx,hf,_⟩ := (chosen ..).mp hi
  rw [free,decide_eq_true_eq,Finset.card_eq_one] at hf
  obtain ⟨v,hv⟩ := hf
  have hh (t : Fin m) (ht : x t = true) (u : Fin d) (hu : a t u = a i l) : t = v := by
    apply mem_singleton.mp
    rw [← hv]
    exact mem_inter.mpr ⟨(active ..).mpr ht,((graph a).mem_row _ _).mpr
      ((memCol ..).mpr ⟨_,hu⟩)⟩
  exact (hh i hx l rfl).trans (hh j hj q he.symm).symm

theorem single_neighbors (a : Ports m n d) (x : Marks m) :
    (graph a).singles (support x) ⊆
      (graph a).neighbors (support x \ support (rest a x)) := by
  intro j hj
  rw [Graph.mem_singles] at hj
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (support x ∩ (graph a).row j).card)
  obtain ⟨hx,hy⟩ := mem_inter.mp hi
  rw [Graph.mem_row] at hy
  refine mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hx,?_⟩,hy⟩
  obtain ⟨k,rfl⟩ := (memCol ..).mp hy
  intro hr
  have := ((remainder _ _ _).mp ((active ..).mp hr)).2 k
  simp [free,hj] at this

theorem reduction (hd : 0 < d) (hr : (graph a).Regular d) (he : (graph a).Expands d R)
    (hx : ((support x).card:ℝ) ≤ R) :
    2*(support (rest a x)).card ≤ (support x).card := by
  let U := support x \ support (rest a x)
  have hc : ((graph a).singles (support x)).card ≤ d*U.card := by
    apply (card_le_card (single_neighbors a x)).trans
    apply (card_biUnion_le).trans
    unfold Graph.Regular at hr
    simp [hr,U,mul_comm]
  have hu : d*U.card + d*(support (rest a x)).card = d*(support x).card := by
    rw [←mul_add,show U.card + (support (rest a x)).card = (support x).card by
      exact card_sdiff_add_card_eq_card (shrinks a x)]
  have hs := Graph.many_singles hr he hx
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [mul_left_comm]
  omega

end Compact

end UnitaryQFT.Preprocessing.Wired
