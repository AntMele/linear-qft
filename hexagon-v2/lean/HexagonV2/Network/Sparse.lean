import HexagonV2.Network.Program

/-!
# Degree bounds of the arithmetic layers

The check graph is the same lossless family used by the distance
proof. Its left degree is 1024. Its right degree is bounded by the
number of positions in one fixed seed.
-/

noncomputable section
namespace HexagonV2.Network
open LinearQFT LinearQFT.Expanders Matrix Finset UnitaryQFT.Batch

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {c d e f n m B C : ℕ}

theorem identity [DecidableEq I] (hb : 1 ≤ B) :
    Sparse (1 : Matrix I I ℤ) B := by
  have hc : fan (1 : Matrix I I ℤ) B := by
    intro i
    refine le_trans (Finset.card_le_one.mpr ?_) hb
    intro x hx y hy
    simp [Matrix.one_apply] at hx hy
    exact hx.trans hy.symm
  exact ⟨by intro i j; by_cases h : i = j <;> simp [Matrix.one_apply,h],hc,
    by simpa using hc⟩

theorem pad [DecidableEq J] (e : I ↪ J) (hb : 1 ≤ B) :
    Sparse (padding e) B := by
  refine ⟨fun i j => by simp [padding]; tauto,?_,?_⟩
  · intro i
    refine le_trans (Finset.card_le_one.mpr ?_) hb
    intro x hx y hy
    simp [padding] at hx hy
    exact hx.symm.trans hy
  · intro j
    apply le_trans _ hb
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    simp [padding] at hx hy
    exact e.injective (hx.trans hy.symm)

def bound (K : Seed) := 1024 + slots K.r

theorem leaf_bound (K : Seed) (p : ℕ) :
    Sparse (incidence (K.graph p)) (bound K) := by
  refine ⟨fun i j => by by_cases h : i ∈ (K.graph p).col j <;> simp [incidence,h],?_,?_⟩
  · intro i
    have hh : univ.filter (fun j => incidence (K.graph p) j i ≠ 0) = (K.graph p).col i := by
      ext j; simp [incidence]
    rw [hh,K.regular]
    exact Nat.le_add_right _ _
  · intro i
    have hh : univ.filter (fun j => (incidence (K.graph p))ᵀ j i ≠ 0) = (K.graph p).row i := by
      ext j; simp [incidence,Decoder.Graph.row]
    rw [hh]
    exact (K.bounded p i).trans (Nat.le_add_left _ _)

theorem sparse_compressor (K : Seed) (p : ℕ) :
    ∃ C : Matrix (Fin (count p K.r)) (Fin (count (p+1) K.r)) ℤ,
      Sparse C (bound K) ∧ Both C (1024 * count (p+1) K.r) ∧
      ∀ x, (wt x : ℝ) ≤ μ * count (p+1) K.r → 4 * wt x ≤ wt (C *ᵥ x) := by
  have he : rows (p+1) K.r = count p K.r := by
    have := rows_room (p+1) K.positive
    rw [K.next] at this
    omega
  rw [← he]
  exact ⟨incidence (K.graph (p+1)),leaf_bound K _,incidence_size (K.regular _),
    incidence_amplifies (K.regular _) (K.expands _)⟩

end HexagonV2.Network
