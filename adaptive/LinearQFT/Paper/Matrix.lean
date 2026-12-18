import LinearQFT.Paper.Factory

/-! Identify the stored adjacency lists with an ordinary binary matrix and the measured sums with matrix multiplication modulo a power of two. -/

noncomputable section
namespace LinearQFT
open Factory Circuit Decoder DecodeRAM Resource Matrix

open Finset
variable {m h p : ℕ}

namespace Decoder.Graph

def matrix (G : Graph m h) : Matrix (Fin h) (Fin m) ℕ :=
  Matrix.of fun j i => if j ∈ G.col i then 1 else 0

theorem matrix_binary (G : Graph m h) (j : Fin h) (i : Fin m) :
    G.matrix j i = 0 ∨ G.matrix j i = 1 := by
  simp only [matrix,Matrix.of_apply]
  split <;> simp

theorem col_sum (G : Graph m h) (i : Fin m) :
    (∑ j, G.matrix j i) = (G.col i).card := by
  simp [matrix]

theorem row_sum (G : Graph m h) (j : Fin h) :
    (∑ i, G.matrix j i) = (G.row j).card := by
  simp [matrix,row]

theorem multiply (G : Graph m h) (z : Fin m → Word p) :
    (G.matrix.map (Nat.cast : ℕ → Word p)) *ᵥ z = G.sums z := by
  funext j
  simp [Matrix.mulVec,dotProduct,matrix,sums,row,ite_mul,← Finset.sum_filter]

end Decoder.Graph

theorem exact_size (A : Family) (i : ℕ) : A.pick (A.batch i) = i := by
  have hh : StrictMono A.batch := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    exact Nat.mul_lt_mul_of_pos_left (A.growing j) (by decide)
  exact le_antisymm (Nat.find_min' (A.unbounded (A.batch i)) le_rfl)
    (hh.le_iff_le.mp (A.pick_lower (A.batch i)))

end LinearQFT
