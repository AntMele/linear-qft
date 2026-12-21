import UnitaryQFT.Phases.Wiring
import LinearQFT.Expanders.Family
import LinearQFT.Decoder.Progress

/-!
# Multiplying the weight of sparse vectors

We use the lossless graphs already proved for the companion paper instead
of the spectral construction in Appendix J. Each singleton neighbor has
an odd output. There are at least 768 times as many such neighbors as odd
input coordinates, more than the factor of four needed by the recursion.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT LinearQFT.Expanders

variable {m n h : ℕ}

def incidence (G : Decoder.Graph n h) : Matrix (Fin h) (Fin n) ℤ :=
  Matrix.of fun j i => if j ∈ G.col i then 1 else 0

theorem incidence_size {G : Decoder.Graph n h} (hr : G.Regular 1024) :
    Both (incidence G) (1024*n) := by
  have he : wires (incidence G) = 1024*n := by
    have hh (i : Fin n) : ∑ j, ((incidence G) j i).natAbs = 1024 := by
      simp [incidence, apply_ite Int.natAbs, hr i]
    simp [wires, hh, Nat.mul_comm]
  rw [← he]
  exact both_layer fun i j => by simp [incidence]; tauto

theorem incidence_singles (G : Decoder.Graph n h) (x : Fin n → ℤ) :
    G.singles (supp 1 x) ⊆ supp 1 (incidence G *ᵥ x) := by
  intro j hj
  obtain ⟨i, hi⟩ := card_eq_one.mp ((G.mem_singles _ _).mp hj)
  have hi' := mem_inter.mp (show i ∈ supp 1 x ∩ G.row j by rw [hi]; simp)
  have hdiv : (2:ℤ)^1 ∣ ∑ k ∈ (G.row j).erase i, x k := by
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hne, hr⟩ := mem_erase.mp hk
    by_contra hn
    have := mem_inter.mpr ⟨(mem_supp _ _ _).mpr hn, hr⟩
    rw [hi] at this
    exact hne (mem_singleton.mp this)
  have he : (incidence G *ᵥ x) j = ∑ k ∈ G.row j, x k := by
    simp [mulVec, dotProduct, incidence, Decoder.Graph.row, sum_filter, ite_mul]
  rw [mem_supp, he, ← add_sum_erase _ _ hi'.2]
  intro hd
  exact (mem_supp _ _ _).mp hi'.1 (by simpa using dvd_sub hd hdiv)

theorem incidence_amplifies {G : Decoder.Graph n h} (hr : G.Regular 1024)
    (he : G.Expands 1024 (μ * n)) (x : Fin n → ℤ) (hx : (wt x : ℝ) ≤ μ * n) :
    4 * wt x ≤ wt (incidence G *ᵥ x) := by
  have h1 := Decoder.Graph.many_singles hr he (S := supp 1 x) hx
  have h2 := card_le_card (incidence_singles G x)
  unfold wt
  omega

/-- At each step the output length is precisely the previous input length. -/
theorem compressor (K : Seed) (p : ℕ) :
    ∃ C : Matrix (Fin (count p K.r)) (Fin (count (p+1) K.r)) ℤ,
      Both C (1024 * count (p+1) K.r) ∧
      ∀ x, (wt x : ℝ) ≤ μ * count (p+1) K.r → 4 * wt x ≤ wt (C *ᵥ x) := by
  have he : rows (p+1) K.r = count p K.r := by
    have := rows_room (p+1) K.positive
    rw [K.next] at this
    omega
  rw [← he]
  exact ⟨incidence (K.graph (p+1)), incidence_size (K.regular _),
    incidence_amplifies (K.regular _) (K.expands _)⟩

end UnitaryQFT.Batch
