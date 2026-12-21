import UnitaryQFT.Phases.Construction

/-!
# Prescribing the pivot bits in Appendix J

The occupied rows are the image of the nonzero codeword positions under
grouping. A pivot selects one contributing bit per occupied row. Given
the decomposition into pivot bits and the other bits, prescribing a
pattern is a permutation of the pivot bits for each fixed choice of the
other bits.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset
open scoped symmDiff

variable {I J R Ω : Type} [Fintype I] [Fintype J] [DecidableEq R]

/-- Grouping at most d positions into a row loses a factor of at most d
in the lower bound on the number of occupied rows. -/
theorem occupied_rows {A : Matrix J I ℤ} {η : ℝ} (ha : Distance η A)
    {x : I → ℤ} (hx : 0 < wt x) (g : J → R) {d : ℕ}
    (hd : ∀ i, (univ.filter (fun j => g j = i)).card ≤ d) :
    η * Fintype.card I ≤ ((supp 1 (A *ᵥ x)).image g).card * (d:ℝ) := by
  let S := supp 1 (A *ᵥ x)
  have he : S.filter (fun j => g j ∈ S.image g) = S :=
    filter_true_of_mem fun j hj => mem_image_of_mem g hj
  have hc : S.card ≤ (S.image g).card * d := by
    have hu := sum_card_fiberwise_eq_card_filter S (S.image g) g
    rw [he] at hu
    rw [← hu]
    refine le_trans (sum_le_card_nsmul _ _ d ?_) (by simp)
    intro i _
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) (hd i)
  apply le_trans (ha x hx)
  exact_mod_cast hc

omit [Fintype J] in
/-- Each occupied row receives its own distinct pivot. -/
theorem distinct_pivots (S : Finset J) (g : J → R) :
    ∃ p : ↥(S.image g) ↪ J, ∀ i, p i ∈ S ∧ g (p i) = i.val := by
  have he : ∀ i : ↥(S.image g), ∃ j, j ∈ S ∧ g j = i.val :=
    fun i => mem_image.mp i.property
  choose p hp using he
  refine ⟨⟨p, ?_⟩, hp⟩
  intro i j hij
  exact Subtype.ext ((hp i).2.symm.trans ((congrArg g hij).trans (hp j).2))

/-- The mask b gives the rows already set to one when all pivots are zero. -/
def prescribe (b : Finset R) : Finset R ≃ Finset R where
  toFun p := p ∆ b
  invFun u := u ∆ b
  left_inv p := by simp
  right_inv u := by simp

variable [Fintype R]

theorem pivot_sum (b : Finset R) (t : ℕ) (V : Finset R → ℂ) :
    (∑ u : Finset R, if (u ∆ b).card ≤ t then V u else 0) =
    ∑ p : Finset R with p.card ≤ t, V (p ∆ b) := by
  rw [sum_filter]
  exact (Equiv.sum_comp (prescribe b) (fun u =>
    if (u ∆ b).card ≤ t then V u else 0)).symm.trans (by simp [prescribe])

/-- The number of pivot assignments producing at most t ones is a
binomial sum, independent of the other bits. -/
theorem pivot_count (b : Finset R) (t : ℕ) :
    (univ.filter fun u : Finset R => (u ∆ b).card ≤ t).card =
      ∑ j ∈ range (Fintype.card R + 1), if j ≤ t then (Fintype.card R).choose j else 0 := by
  have hg := Equiv.sum_comp (prescribe b)
    (fun p => if p.card ≤ t then (1:ℕ) else 0)
  have hh := sum_powerset_apply_card (x := (univ : Finset R))
    (fun j => if j ≤ t then (1:ℕ) else 0)
  simp [prescribe] at hg
  simp [smul_eq_mul] at hh
  exact hg.trans hh

section Toggle

variable [DecidableEq J]

/-- XOR the selected codeword bits separately within each row. -/
def pattern (g : J → R) (S ω : Finset J) : Finset R :=
  univ.filter fun i => (ω ∩ S.filter (fun j => g j = i)).card % 2 = 1

omit [Fintype J] in
theorem toggle_pattern (g : J → R) (S : Finset J) (p : R ↪ J)
    (hp : ∀ i, p i ∈ S ∧ g (p i) = i) (ω : Finset J) (T : Finset R) :
    pattern g S (ω ∆ T.map p) = pattern g S ω ∆ T := by
  ext i
  let row := S.filter fun j => g j = i
  have he : T.map p ∩ row = if i ∈ T then {p i} else ∅ := by
    ext j
    rw [mem_inter, mem_map]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, h⟩
      have hki : k = i := (hp k).2.symm.trans (mem_filter.mp h).2
      subst k
      simp [hk]
    · split_ifs with h
      · intro hj
        rw [mem_singleton] at hj
        subst j
        exact ⟨⟨i,h,rfl⟩, mem_filter.mpr (hp i)⟩
      · simp
  simp only [pattern, mem_filter, mem_univ, true_and, mem_symmDiff,
    LinearQFT.Decoder.xor_inter]
  have hcard := LinearQFT.Decoder.xor_size (ω ∩ row) (T.map p ∩ row)
  change ((ω ∩ row) ∆ (T.map p ∩ row)).card % 2 = 1 ↔
    (ω ∩ row).card % 2 = 1 ∧ i ∉ T ∨ i ∈ T ∧ ¬(ω ∩ row).card % 2 = 1
  by_cases hi : i ∈ T
  · rw [he, if_pos hi, card_singleton] at hcard
    rw [he, if_pos hi]
    simp only [hi, not_true, and_false, false_or, true_and]
    omega
  · rw [he, if_neg hi, show (∅ : Finset J) = ⊥ from rfl, symmDiff_bot]
    simp [hi]

omit [Fintype J] in
theorem prescribe_pattern (g : J → R) (S : Finset J) (p : R ↪ J)
    (hp : ∀ i, p i ∈ S ∧ g (p i) = i) (ω : Finset J) (T : Finset R) :
    pattern g S (ω ∆ (pattern g S ω ∆ T).map p) = T := by
  rw [toggle_pattern g S p hp]
  simp

end Toggle

variable [Fintype Ω]

/-- Weighted identity for the subtractions. Here Ω consists of the
nonpivot bits and b gives their contribution to the selected rows. -/
theorem pivot_average (b : Ω → Finset R) (t : ℕ) (V : Ω → Finset R → ℂ) :
    (∑ ω, ∑ u : Finset R, if (u ∆ b ω).card ≤ t then V ω u else 0) /
      (Fintype.card Ω * (2:ℂ)^Fintype.card R) =
    (1 / (2:ℂ)^Fintype.card R) *
      ∑ p : Finset R with p.card ≤ t, (∑ ω, V ω (p ∆ b ω)) / Fintype.card Ω := by
  simp_rw [pivot_sum]
  rw [sum_comm, ← sum_div]
  ring

/-- The final comparison accepts exactly three of the available words. -/
theorem comparison_count {h w : ℕ} (hw : w + 2 ≤ h) :
    (univ.filter fun i : Fin (2^(h-w)) => i.val < 3).card = 3 := by
  have h4 : 4 ≤ 2^(h-w) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ h-w)
  have he : (univ.filter fun i : Fin (2^(h-w)) => i.val < 3) =
      (univ : Finset (Fin 3)).map (Fin.castLEEmb (by omega)) := by
    ext i
    rw [mem_filter, mem_map]
    constructor
    · exact fun hi => ⟨⟨i.val, hi.2⟩, mem_univ _, Fin.ext rfl⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨mem_univ _, j.isLt⟩
  rw [he, card_map, card_univ, Fintype.card_fin]

theorem subtraction_weight {h w : ℕ} (hw : w + 2 ≤ h) :
    (1/4:ℝ) * (1/2^w) *
      ((univ.filter fun i : Fin (2^(h-w)) => i.val < 3).card / (2:ℝ)^(h-w)) =
    (3/4:ℝ) * (1 / 2^h) := by
  have he : (2:ℝ)^h = 2^w * 2^(h-w) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [comparison_count hw, he]
  push_cast
  field_simp

end UnitaryQFT.Batch
