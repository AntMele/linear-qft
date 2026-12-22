import HexagonV2.Checks.Threshold

/-!
# Reliability of the list check

The acceptance probability approximates the equality test uniformly
in both labels. The rate accounts for every possible transcript.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

variable [DecidableEq J]

theorem reliability {E : Matrix J I ℤ} (h : separates E s t) (x y : I → Word s)
    {p : J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ j b, b ≠ truth (encode E x) (encode E y) j → probability (p j) b ≤ δ) :
    |threshold t p - (if x = y then 1 else 0)| ≤ 2^Fintype.card J * δ^(t+1) := by
  let v := truth (encode E x) (encode E y)
  have heq : (if x = y then (1:ℝ) else 0) = ∑ u, if x = y then law p u else 0 := by
    by_cases hr : x = y <;> simp [hr,law_sum]
  unfold threshold
  rw [heq, ← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _u : J → Bool, δ^(t+1) := by
      apply sum_le_sum
      intro u _
      by_cases hg : (errors u v).card ≤ t
      · rw [if_congr (decision h x y u hg) rfl rfl,sub_self,abs_zero]
        exact pow_nonneg hδ.1 _
      · have hb := law_bound hp hδ v he u (lt_of_not_ge hg)
        have hn : 0 ≤ law p u := prod_nonneg (fun j _ => (prob_mem (hp j) _).1)
        split_ifs <;> simp [abs_of_nonneg hn, hb, pow_nonneg hδ.1]
    _ = _ := by simp

theorem error_rate {δ : ℝ} (hδ : 0 ≤ δ) {r ℓ a : ℕ} (h : δ ≤ 1 / 2^ℓ)
    (hr : r + a ≤ ℓ * (t+1)) :
    2^a * δ^(t+1) ≤ 1 / 2^r := by
  calc
    _ ≤ 2^a * ((1:ℝ)/2^ℓ)^(t+1) := by gcongr
    _ = 2^a / (2:ℝ)^(ℓ * (t+1)) := by rw [div_pow,one_pow,mul_one_div,pow_mul]
    _ ≤ 2^a / (2:ℝ)^(r+a) := by gcongr; norm_num
    _ = _ := by rw [pow_add]; field_simp

end HexagonV2.Checks
