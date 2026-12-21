import UnitaryQFT.Phases.Projection

/-!
# Detecting the first nonzero bit plane (Appendix D)

The label d alone identifies the first nonzero bit plane of a surviving
character. Zero rows of the data encoder provide an additional necessary
condition on the selected plane. Both facts hold for each fixed shift matrix.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

theorem supp_congr {u v : I → ℤ} (h : supp s (u - v) = ∅) :
    supp s u = supp s v := by
  ext i
  have hd : (2 : ℤ)^s ∣ u i - v i := (supp_eq_empty _ _).mp h i
  simp only [mem_supp]
  apply not_congr
  constructor
  · intro hu
    simpa using dvd_sub hu hd
  · intro hv
    simpa using dvd_add hd hv

/-- Concatenate the columns of the two matrices. -/
def encoder (G H : Matrix J I ℤ) : Matrix J (I ⊕ I) ℤ :=
  Matrix.of fun i => Sum.elim (G i) (H i)

omit [Fintype J] in
theorem encoder_mul (G H : Matrix J I ℤ) (u v : I → ℤ) :
    encoder G H *ᵥ Sum.elim u v = G *ᵥ u + H *ᵥ v := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_sum_type, encoder]

/-- At every width where d vanishes, all the other labels vanish as well.
The support bound on c is the only low-order hypothesis needed here. -/
theorem surviving_zero {G H : Matrix J I ℤ} {L : Matrix J J ℤ}
    {u v : I → ℤ} {c d : J → ℤ} (h : BinaryDistance (encoder G H) t)
    (hc : (supp s c).card ≤ t) (ha : supp s (check G H L u v c d) = ∅)
    (hd : supp s d = ∅) :
    supp s u = ∅ ∧ supp s v = ∅ ∧ supp s c = ∅ := by
  have hz := encode_zero (H * Gᵀ + Lᵀ) hd
  have he : supp s (encoder G H *ᵥ Sum.elim u v) = supp s c := by
    apply supp_congr
    rw [encoder_mul]
    rw [supp_eq_empty] at *
    intro i
    have hj := dvd_sub (ha i) (hz i)
    simpa only [check, Pi.add_apply, add_sub_cancel_right] using hj
  have huv : supp s (Sum.elim u v) = ∅ := by
    by_contra hne
    have hgt := lift_distance h hne
    rw [he] at hgt
    exact (not_lt_of_ge hc) hgt
  have hz' := (supp_eq_empty _ _).mp huv
  exact ⟨(supp_eq_empty _ _).mpr fun i => hz' (.inl i),
    (supp_eq_empty _ _).mpr fun i => hz' (.inr i), he.symm.trans (encode_zero _ huv)⟩

variable [DecidableEq J]

/-- The mask with a one in bit j on precisely the coordinates in S. -/
def plane (j : ℕ) (S : Finset J) : J → ℤ := fun i => if i ∈ S then 2^j else 0

private theorem next_bit (j : ℕ) (a : ℤ) :
    (2:ℤ)^(j+1) ∣ a - 2^j ↔ (2:ℤ)^j ∣ a ∧ ¬(2:ℤ)^(j+1) ∣ a := by
  by_cases h : (2:ℤ)^j ∣ a
  · obtain ⟨k, rfl⟩ := h
    have hn : (2:ℤ)^j ≠ 0 := by positivity
    rw [pow_succ, ← mul_sub_one, mul_dvd_mul_iff_left hn, mul_dvd_mul_iff_left hn]
    exact ⟨fun h => ⟨dvd_mul_right _ _, by omega⟩, fun h => by omega⟩
  · have hh : ¬ (2:ℤ)^(j+1) ∣ a - 2^j := by
      intro hk
      have := (pow_dvd_pow (2:ℤ) (Nat.le_succ j)).trans hk
      exact h (by simpa using dvd_add this (dvd_refl ((2:ℤ)^j)))
    simp [hh, h]

/-- Matching a mask is equivalent to zero lower bits and the given support
when the next bit is included. -/
theorem plane_iff (d : J → ℤ) (j : ℕ) (S : Finset J) :
    supp (j+1) (d - plane j S) = ∅ ↔ supp j d = ∅ ∧ S = supp (j+1) d := by
  rw [supp_eq_empty, supp_eq_empty, Finset.ext_iff, ← forall_and]
  apply forall_congr'
  intro i
  simp only [Pi.sub_apply, plane, mem_supp]
  by_cases hi : i ∈ S
  · simp [hi, next_bit]
  · simp only [hi, ↓reduceIte, sub_zero, false_iff, not_not]
    exact ⟨fun h => ⟨(pow_dvd_pow _ (Nat.le_succ j)).trans h, h⟩, And.right⟩

omit [DecidableEq J] in
/-- On any zero row of the encoder, only c and the skew shift can contribute. -/
theorem zero_row {G H : Matrix J I ℤ} (L : Matrix J J ℤ)
    (u v : I → ℤ) (c d : J → ℤ) (i : J)
    (hG : ∀ k, G i k = 0) (hH : ∀ k, H i k = 0) :
    check G H L u v c d i = (Lᵀ *ᵥ d) i - c i := by
  rw [check, add_mulVec, ← mulVec_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply, mulVec, dotProduct, hG, hH, zero_mul,
    Finset.sum_const_zero]
  ring

/-- The selected pattern can be computed modulo two, independently of j. -/
theorem binary_pattern (L : Matrix J J ℤ) (j : ℕ) (S : Finset J) :
    supp (j+1) (Lᵀ *ᵥ plane j S) = supp 1 (Lᵀ *ᵥ plane 0 S) := by
  have he : plane j S = (2:ℤ)^j • plane 0 S := by
    ext i
    simp [plane]
  rw [he, mulVec_smul]
  ext i
  simp only [mem_supp, pow_succ, Pi.smul_apply, smul_eq_mul, pow_zero, one_mul,
    mul_dvd_mul_iff_left (by positivity : (2:ℤ)^j ≠ 0)]

/-- A surviving mask can have at most t nonzero test bits on the selected
zero rows. The choice of rows may depend on the mask. -/
theorem necessary_condition {G H : Matrix J I ℤ} {L : Matrix J J ℤ}
    {u v : I → ℤ} {c d : J → ℤ} (hc : (supp s c).card ≤ t)
    (ha : supp s (check G H L u v c d) = ∅)
    {j : ℕ} (hj : j < s) {S : Finset J} (hp : supp (j+1) (d - plane j S) = ∅)
    (rows : Finset J) (hrows : ∀ i ∈ rows, ∀ k, G i k = 0 ∧ H i k = 0) :
    (supp 1 (Lᵀ *ᵥ plane 0 S) ∩ rows).card ≤ t := by
  rw [← binary_pattern L j S]
  have he := encode_zero Lᵀ hp
  rw [mulVec_sub] at he
  rw [← supp_congr he]
  refine le_trans (card_le_card ?_) hc
  intro i hi
  obtain ⟨hi, hrow⟩ := mem_inter.mp hi
  have hz := (supp_eq_empty _ _).mp ha i
  rw [zero_row _ _ _ _ _ i (fun k => (hrows i hrow k).1) (fun k => (hrows i hrow k).2)] at hz
  rw [mem_supp] at *
  intro hci
  apply hi
  apply (pow_dvd_pow _ hj).trans
  simpa using dvd_add hz hci

end UnitaryQFT.Batch
