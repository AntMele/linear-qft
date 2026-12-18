import LinearQFT.Decoder.Streaming

/-!
Four disjoint copies of a graph followed by zero rows. The new graph has
4m columns and exactly m rows. Expansion is applied in each component to
the part of the error set in that component.
-/

namespace LinearQFT.Decoder.Graph
open Finset

variable {m h d D : ℕ}

def slot (le : 4*h ≤ m) (a : Fin 4) (j : Fin h) : Fin m :=
  Fin.castLE le (finProdFinEquiv (a,j))

theorem slot_eq (le : 4*h ≤ m) {a b : Fin 4} {i j : Fin h} :
    slot le a i = slot le b j ↔ a = b ∧ i = j := by
  simp [slot, (Fin.castLE_injective le).eq_iff]

def four (G : Graph m h) (le : 4*h ≤ m) : Graph (4*m) m where
  col x :=
    let z := (finProdFinEquiv (m := 4) (n := m)).symm x
    (G.col z.2).image (slot le z.1)

theorem four_col (G : Graph m h) (le : 4*h ≤ m) (a : Fin 4) (i : Fin m) :
    (G.four le).col (finProdFinEquiv (a,i)) = (G.col i).image (slot le a) := by
  simp only [four, Equiv.symm_apply_apply]

theorem four_regular {G : Graph m h} (le : 4*h ≤ m) (hr : G.Regular d) :
    (G.four le).Regular d := by
  intro x
  obtain ⟨⟨a,i⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := m)).surjective x
  rw [four_col, card_image_of_injective, hr]
  intro j j' he
  exact ((slot_eq le).mp he).2

theorem four_row (G : Graph m h) (le : 4*h ≤ m) (a : Fin 4) (j : Fin h) :
    (G.four le).row (slot le a j) =
      (G.row j).image (fun i => finProdFinEquiv (a,i)) := by
  ext x
  obtain ⟨⟨b,i⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := m)).surjective x
  simp [four_col, slot_eq, eq_comm]

theorem padded_empty (G : Graph m h) (le : 4*h ≤ m) (k : Fin m)
    (hk : ¬∃ a j, slot le a j = k) : (G.four le).row k = ∅ := by
  ext x
  obtain ⟨⟨a,i⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := m)).surjective x
  simp only [mem_row, four_col, mem_image, notMem_empty, iff_false]
  rintro ⟨j,_,hj⟩
  exact hk ⟨a,j,hj⟩

theorem four_bounded {G : Graph m h} (le : 4*h ≤ m) (hb : G.Bounded D) :
    (G.four le).Bounded D := by
  intro k
  by_cases hk : ∃ a j, slot le a j = k
  · obtain ⟨a,j,rfl⟩ := hk
    rw [four_row]
    exact card_image_le.trans (hb j)
  · rw [padded_empty _ _ _ hk, card_empty]
    exact Nat.zero_le _

def part (S : Mask (4*m)) (a : Fin 4) : Mask m :=
  univ.filter (fun i => finProdFinEquiv (a,i) ∈ S)

theorem sum_parts (S : Mask (4*m)) : ∑ a : Fin 4, (part S a).card = S.card := by
  have he := Equiv.sum_comp (finProdFinEquiv (m := 4) (n := m))
    (fun i => if i ∈ S then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type, sum_ite_mem] at he
  simp only [part, card_filter]
  simpa using he

theorem parts_le (S : Mask (4*m)) (a : Fin 4) : (part S a).card ≤ S.card := by
  have he := single_le_sum (f := fun b => (part S b).card)
    (fun _ _ => Nat.zero_le _) (mem_univ a)
  rwa [sum_parts] at he

theorem neighborhood_decomposition (G : Graph m h) (le : 4*h ≤ m) (S : Mask (4*m)) :
    ((G.four le).neighbors S).card = ∑ a : Fin 4, (G.neighbors (part S a)).card := by
  let T (a : Fin 4) := (G.neighbors (part S a)).image (slot le a)
  have he : (G.four le).neighbors S = univ.biUnion T := by
    ext j
    simp only [T, neighbors, part, mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x,hx,hj⟩
      obtain ⟨⟨a,i⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := m)).surjective x
      rw [four_col, mem_image] at hj
      obtain ⟨k,hk,hj⟩ := hj
      exact ⟨a,k,⟨i,hx,hk⟩,hj⟩
    · rintro ⟨a,k,⟨i,hi,hk⟩,rfl⟩
      refine ⟨finProdFinEquiv (a,i),hi,?_⟩
      rw [four_col]
      exact mem_image_of_mem _ hk
  have hd : (↑(univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint T := by
    intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro j ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨k,_,he⟩ := mem_image.mp hb
    exact hab ((slot_eq le).mp he).1.symm
  rw [he, card_biUnion hd]
  apply sum_congr rfl
  intro a _
  exact card_image_of_injective _ fun _ _ h => ((slot_eq le).mp h).2

theorem four_expands {G : Graph m h} (le : 4*h ≤ m) {r : ℝ} (he : G.Expands d r) :
    (G.four le).Expands d r := by
  intro S hs
  have h (a : Fin 4) : ((part S a).card : ℝ) ≤ r :=
    le_trans (Nat.cast_le.mpr (parts_le S a)) hs
  rw [neighborhood_decomposition, ← sum_parts S, mul_sum, mul_sum, mul_sum]
  exact sum_le_sum fun a _ => he _ (h a)

end LinearQFT.Decoder.Graph
