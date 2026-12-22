import HexagonV2.Twice.Scalar

/-!
# Lower bound on the normalization

The per-word preparation is accurate enough that the scalar remains
at least one half even after both checks on the full list.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

theorem power_lower {n : ℕ} {a d : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (he : 1 - a ≤ d) (hm : n*d ≤ 1/2) :
    a^n ∈ Set.Icc (1/2:ℝ) 1 := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ a - 1 by linarith [ha.1]) n
  rw [show 1+(a-1) = a by ring] at h
  have hs := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans hm
  exact ⟨by linarith,pow_le_one₀ ha.1 ha.2⟩

variable {s : ℕ} {U : Sq (Word s × B)} {b : B} {d : ℝ}

theorem mean_bounds (hu : IsIso U) (hd : Near (U * init _ b) (init _ b * qft s) d) :
    meanProb b U ∈ Set.Icc (0:ℝ) 1 ∧ 1 - meanProb b U ≤ 2*d := by
  let V := coordinates (qft s) U
  have hv : IsIso V := coordinates_iso (qft_iso s) hu
  have he (z : Word s) : 1-2*d ≤ agree V b z z := by
    have h := agree_near hv (coordinates_near (qft_iso s) hd) z z
    rw [if_pos rfl] at h
    linarith [(abs_le.mp h).1]
  have hm := avg_mono he
  rw [avg_constant] at hm
  refine ⟨avg_mem (fun z => entry_unit hv _ _),?_⟩
  change 1 - avg (fun z => agree V b z z) ≤ _
  linarith

theorem batch_lower {K : ℕ} (hu : IsIso U)
    (hd : Near (U * init _ b) (init _ b * qft s) d) (hm : 8*(K:ℝ)*d ≤ 1) :
    meanProb b U ^ (2*K) ∈ Set.Icc (1/2:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := mean_bounds hu hd
  refine power_lower ha hb ?_
  push_cast; linarith

end HexagonV2.Twice
