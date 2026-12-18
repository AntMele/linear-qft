import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
A parity check matrix stored by columns. Rows are defined by incidence,
so consistency never needs to be assumed. The expansion requirement is
stated as an integer inequality with the paper's constant 7/8.
-/

namespace LinearQFT.Decoder
open Finset
open scoped symmDiff

abbrev Mask (m : ℕ) := Finset (Fin m)

variable {m h d D : ℕ}

theorem xor_size {A : Type} [DecidableEq A] (S T : Finset A) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have he : S ∆ T = (S \ T) ∪ (T \ S) := by
    ext x; simp [mem_symmDiff]
  have hd : Disjoint (S \ T) (T \ S) := by
    rw [disjoint_left]
    exact fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [he, card_union_of_disjoint hd]
  have hs := card_sdiff_add_card_inter S T
  have ht := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at ht
  omega

theorem xor_inter {A : Type} [DecidableEq A] (S T R : Finset A) :
    (S ∆ T) ∩ R = (S ∩ R) ∆ (T ∩ R) := by
  ext i
  simp only [mem_symmDiff, mem_inter]
  tauto

theorem card_inter_as_sum {A : Type} [DecidableEq A] (S T : Finset A) :
    (S ∩ T).card = ∑ i ∈ S, if i ∈ T then (1:ℕ) else 0 := by
  rw [sum_ite_mem]
  simp

structure Graph (m h : ℕ) where
  col : Fin m → Mask h

namespace Graph

def row (G : Graph m h) (j : Fin h) : Mask m :=
  univ.filter (fun i => j ∈ G.col i)

@[simp] theorem mem_row (G : Graph m h) (i : Fin m) (j : Fin h) :
    i ∈ G.row j ↔ j ∈ G.col i := by simp [row]

def neighbors (G : Graph m h) (S : Mask m) : Mask h := S.biUnion G.col
def singles (G : Graph m h) (S : Mask m) : Mask h :=
  univ.filter (fun j => (S ∩ G.row j).card = 1)
def syndrome (G : Graph m h) (S : Mask m) : Mask h :=
  univ.filter (fun j => (S ∩ G.row j).card % 2 = 1)

def Regular (G : Graph m h) (d : ℕ) : Prop := ∀ i, (G.col i).card = d
def Bounded (G : Graph m h) (D : ℕ) : Prop := ∀ j, (G.row j).card ≤ D
def Expands (G : Graph m h) (d : ℕ) (radius : ℝ) : Prop :=
  ∀ S : Mask m, (S.card:ℝ) ≤ radius → 7 * (d*S.card) ≤ 8 * (G.neighbors S).card

@[simp] theorem mem_neighbors (G : Graph m h) (S : Mask m) (j : Fin h) :
    j ∈ G.neighbors S ↔ 0 < (S ∩ G.row j).card := by
  rw [neighbors, mem_biUnion, card_pos]
  simp [Finset.Nonempty]

@[simp] theorem mem_singles (G : Graph m h) (S : Mask m) (j : Fin h) :
    j ∈ G.singles S ↔ (S ∩ G.row j).card = 1 := by simp [singles]

@[simp] theorem mem_syndrome (G : Graph m h) (S : Mask m) (j : Fin h) :
    j ∈ G.syndrome S ↔ (S ∩ G.row j).card % 2 = 1 := by simp [syndrome]

theorem syndrome_xor (G : Graph m h) (S T : Mask m) :
    G.syndrome (S ∆ T) = G.syndrome S ∆ G.syndrome T := by
  ext j
  rw [mem_syndrome, xor_inter, mem_symmDiff, mem_syndrome, mem_syndrome]
  have := xor_size (S ∩ G.row j) (T ∩ G.row j)
  omega

@[simp] theorem syndrome_empty (G : Graph m h) : G.syndrome ∅ = ∅ := by
  ext
  simp

@[simp] theorem syndrome_singleton (G : Graph m h) (i : Fin m) :
    G.syndrome {i} = G.col i := by
  ext j
  rw [mem_syndrome, card_inter_as_sum, sum_singleton]
  by_cases hj : j ∈ G.col i <;> simp [hj]

theorem singles_subset (G : Graph m h) (S : Mask m) : G.singles S ⊆ G.syndrome S := by
  intro j hj
  rw [mem_syndrome, (G.mem_singles S j).mp hj]

theorem syndrome_subset (G : Graph m h) (S : Mask m) : G.syndrome S ⊆ G.neighbors S := by
  intro j hj
  rw [mem_syndrome] at hj
  rw [mem_neighbors]
  omega

/-- Count the incidence edges between two sets in both orders. -/
theorem incidence (G : Graph m h) (S : Mask m) (T : Mask h) :
    ∑ j ∈ T, (S ∩ G.row j).card = ∑ i ∈ S, (T ∩ G.col i).card := by
  simp only [card_inter_as_sum, mem_row]
  rw [sum_comm]

theorem edges {G : Graph m h} (hr : G.Regular d) (S : Mask m) :
    ∑ j, (S ∩ G.row j).card = d*S.card := by
  rw [incidence]
  simp [hr _, mul_comm]

theorem initial_bound {G : Graph m h} (hr : G.Regular d) (S : Mask m) :
    (G.syndrome S).card ≤ d*S.card := by
  refine (card_le_card (G.syndrome_subset S)).trans ?_
  unfold neighbors
  refine (card_biUnion_le).trans ?_
  simp [hr _, mul_comm]

end Graph
end LinearQFT.Decoder
