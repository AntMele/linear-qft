import UnitaryQFT.Phases.Planes

/-!
# Signed cancellation of low-order characters (Appendix D)

We work with one fixed choice of the shift matrix. The sum of projections
telescopes over the possible bit positions. The sign of each subtraction
and the restriction to selected zero rows are part of the definition.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {s t : ℕ}

/-- The signed projection on a single character. -/
def projection (d : J → ℤ) (j : ℕ) (S : Finset J) : ℂ :=
  ∏ i, meanChar (j+1) ((d - plane j S) i)

theorem projection_eq (d : J → ℤ) (j : ℕ) (S : Finset J) :
    projection d j S = if supp j d = ∅ ∧ S = supp (j+1) d then 1 else 0 := by
  unfold projection
  split_ifs with h
  · have he := (supp_eq_empty _ _).mp ((plane_iff _ _ _).mpr h)
    exact prod_eq_one fun i _ => by rw [meanChar_eq, if_pos (he i)]
  · have hn := mt (plane_iff _ _ _).mp h
    rw [supp_eq_empty] at hn
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact prod_eq_zero (mem_univ i) (by rw [meanChar_eq, if_neg hi])

/-- The selected zero rows may depend on the mask S. -/
def masks (L : Matrix J J ℤ) (rows : Finset J → Finset J) (t : ℕ) : Finset (Finset J) :=
  (univ : Finset J).powerset.filter fun S =>
    S ≠ ∅ ∧ S.card ≤ t ∧ (supp 1 (Lᵀ *ᵥ plane 0 S) ∩ rows S).card ≤ t

/-- At each step we remove just the characters with zero lower bits
and a nonzero new bit plane. -/
theorem projection_step (d : J → ℤ) (j : ℕ) (M : Finset (Finset J))
    (h : ∀ S, S ≠ ∅ → supp (j+1) (d - plane j S) = ∅ → S ∈ M)
    (h₀ : ∅ ∉ M) :
    (∑ S ∈ M, projection d j S) =
      (if supp j d = ∅ then (1:ℂ) else 0) -
      (if supp (j+1) d = ∅ then 1 else 0) := by
  simp_rw [projection_eq]
  by_cases hj : supp j d = ∅
  · simp only [hj, true_and, ↓reduceIte]
    rw [sum_ite_eq']
    by_cases hn : supp (j+1) d = ∅
    · simp [hn, h₀]
    · have hm := h _ hn ((plane_iff _ _ _).mpr ⟨hj, rfl⟩)
      simp [hn, hm]
  · have hn : supp (j+1) d ≠ ∅ :=
      fun he => hj (Finset.subset_empty.mp (he ▸ supp_mono (Nat.le_succ j) d))
    simp [hj, hn]

theorem projection_total {G H : Matrix J I ℤ} {L : Matrix J J ℤ}
    {u v : I → ℤ} {c d : J → ℤ}
    (rows : Finset J → Finset J)
    (hrows : ∀ S, ∀ i ∈ rows S, ∀ k, G i k = 0 ∧ H i k = 0)
    (hc : (supp s c).card ≤ t) (hd : (supp s d).card ≤ t)
    (ha : supp s (check G H L u v c d) = ∅) :
    (∑ j ∈ range s, ∑ S ∈ masks L rows t, projection d j S) =
      1 - (if supp s d = ∅ then (1:ℂ) else 0) := by
  let f := fun j => if supp j d = ∅ then (1:ℂ) else 0
  calc
    _ = ∑ j ∈ range s, (f j - f (j+1)) := by
      refine sum_congr rfl fun j hj => projection_step d j _ ?_ ?_
      · intro S hn hp
        have hjs := mem_range.mp hj
        have hs : S.card ≤ t := by
          rw [((plane_iff _ _ _).mp hp).2]
          exact le_trans (card_le_card (supp_mono hjs _)) hd
        exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
          hn, hs, necessary_condition hc ha hjs hp (rows S) (hrows S)⟩
      · simp [masks]
    _ = _ := by rw [sum_range_sub']; simp [f, supp_zero]

/-- The signed subtraction on one Fourier character, for fixed shift matrix L. -/
def signedCharacter (s t : ℕ) (G H : Matrix J I ℤ) (L : Matrix J J ℤ)
    (rows : Finset J → Finset J) (x y u v : I → ℤ) (c d : J → ℤ) : ℂ :=
  shiftAverage s G H L x y u v c d *
    (1 - ∑ j ∈ range s, ∑ S ∈ masks L rows t, projection d j S)

omit [DecidableEq J] in
private theorem zero_dot {u : I → ℤ} (h : supp s u = ∅) (v : I → ℤ) :
    (2:ℤ)^s ∣ u ⬝ᵥ v :=
  dvd_sum fun i _ => dvd_mul_of_dvd_left ((supp_eq_empty _ _).mp h i) _

theorem constant_character {G H : Matrix J I ℤ} {L : Matrix J J ℤ}
    (x y : I → ℤ) {u v : I → ℤ} {c d : J → ℤ}
    (hu : supp s u = ∅) (hv : supp s v = ∅) (hc : supp s c = ∅) (hd : supp s d = ∅) :
    shiftAverage s G H L x y u v c d = 1 := by
  have he (r : J → ℤ) : ((exponent G H L x y u v c d r : ℤ) : Word s) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact dvd_add (dvd_add (dvd_add (zero_dot hu _) (zero_dot hv _))
      (zero_dot hc _)) (zero_dot hd _)
  unfold shiftAverage
  simp_rw [he]
  simp [Word, ZMod.card]

variable [DecidableEq I]

/-- Every nonconstant low-order character cancels, even before averaging
over the shift matrix. Constant characters have multiplier one. -/
theorem signed_character_eq {G H : Matrix J I ℤ} (L : Matrix J J ℤ)
    (rows : Finset J → Finset J) (x y u v : I → ℤ) (c d : J → ℤ)
    (h : BinaryDistance (encoder G H) t)
    (hrows : ∀ S, ∀ i ∈ rows S, ∀ k, G i k = 0 ∧ H i k = 0)
    (hc : (supp s c).card ≤ t) (hd : (supp s d).card ≤ t) :
    signedCharacter s t G H L rows x y u v c d =
      if supp s u = ∅ ∧ supp s v = ∅ ∧ supp s c = ∅ ∧ supp s d = ∅ then 1 else 0 := by
  unfold signedCharacter
  split_ifs with hconst
  · obtain ⟨hu, hv, hc₀, hd₀⟩ := hconst
    rw [constant_character x y hu hv hc₀ hd₀]
    have hn (j : ℕ) (hj : j ∈ range s) (S : Finset J) (hs : S ∈ masks L rows t) :
        projection d j S = 0 := by
      have hzero : supp (j+1) d = ∅ := by
        apply Finset.subset_empty.mp
        rw [← hd₀]
        exact supp_mono (mem_range.mp hj) _
      rw [projection_eq, hzero]
      simp [(mem_filter.mp hs).2.1]
    rw [sum_eq_zero (fun j hj => sum_eq_zero (hn j hj))]
    simp
  · by_cases ha : supp s (check G H L u v c d) = ∅
    · have hn : supp s d ≠ ∅ := by
        intro hz
        obtain ⟨hu, hv, hc₀⟩ := surviving_zero h hc ha hz
        exact hconst ⟨hu, hv, hc₀, hz⟩
      rw [projection_total rows hrows hc hd ha, if_neg hn]
      ring
    · rw [character_average, if_neg ha, zero_mul]

end UnitaryQFT.Batch
