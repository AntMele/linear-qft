import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
Appendix M. We use indices 0 through m-1. The ordered choices at each
degree give the coefficients of the inverse power, including m = 0.
The estimate on the discarded degrees also applies to complex errors.
-/

noncomputable section
namespace UnitaryQFT.Inverse
open Finset

variable {m k K P : ℕ} {δ : ℂ}

/-- The nondecreasing lists accepted by the comparison circuit. -/
abbrev Ordered (m k : ℕ) :=
  { f : Fin k → Fin m // ∀ i j, i ≤ j → f i ≤ f j }

def forgetOrder (f : Ordered m k) : Sym (Fin m) k :=
  Sym.mk ↑(List.ofFn f.val) (by simp)

theorem forgetOrder_bijective (m k : ℕ) :
    Function.Bijective (forgetOrder (m := m) (k := k)) := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply List.ofFn_injective
    have same : (↑(List.ofFn f.val) : Multiset (Fin m)) = ↑(List.ofFn g.val) :=
      congrArg (fun s : Sym (Fin m) k => (s : Multiset (Fin m))) h
    apply List.eq_of_perm_of_sorted (r := (LE.le (α := Fin m))) (Multiset.coe_eq_coe.mp same)
    · exact List.pairwise_ofFn.mpr fun i j hij => f.property i j hij.le
    · exact List.pairwise_ofFn.mpr fun i j hij => g.property i j hij.le
  · intro s
    let l := Multiset.sort (LE.le (α := Fin m)) (s : Multiset (Fin m))
    have hl : l.length = k := (Multiset.length_sort _).trans Sym.card_coe
    obtain ⟨f, hf⟩ : ∃ f : Fin k → Fin m, List.ofFn f = l := by
      rw [← hl]
      exact ⟨l.get, List.ofFn_get l⟩
    have hs : List.Pairwise (LE.le (α := Fin m)) (List.ofFn f) := by
      rw [hf]
      exact Multiset.sort_sorted _ _
    have hf' : ∀ i j, i ≤ j → f i ≤ f j := by
      intro i j h
      rcases h.eq_or_lt with rfl | lt
      · exact le_rfl
      · exact List.pairwise_ofFn.mp hs lt
    refine ⟨⟨f,hf'⟩, Sym.ext ?_⟩
    change (↑(List.ofFn f) : Multiset (Fin m)) = ↑s
    rw [hf]
    exact Multiset.sort_eq _ _

theorem ordered_count (m k : ℕ) : Fintype.card (Ordered m k) = Nat.multichoose m k := by
  rw [← Sym.card_sym_fin_eq_multichoose]
  exact Fintype.card_congr (Equiv.ofBijective _ (forgetOrder_bijective m k))

theorem ordered_le (m k : ℕ) : Fintype.card (Ordered m k) ≤ m ^ k := by
  simpa using Fintype.card_le_of_injective (fun f : Ordered m k => f.val) Subtype.val_injective

/-- The coefficient is obtained by summing once for every accepted list. -/
def term (m : ℕ) (δ : ℂ) (k : ℕ) := ∑ _ : Ordered m k, δ ^ k

theorem term_eq (m : ℕ) (δ : ℂ) (k : ℕ) :
    term m δ k = ↑(Nat.multichoose m k) * δ ^ k := by
  simp [term, ordered_count]

theorem term_norm (m : ℕ) (δ : ℂ) (k : ℕ) :
    ‖term m δ k‖ ≤ (m * ‖δ‖) ^ k := by
  rw [term_eq, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← ordered_count]
  exact_mod_cast ordered_le m k

/-- The inverse power as a sum over ordered indices. -/
theorem inverse_series (m : ℕ) (h : ‖δ‖ < 1) :
    HasSum (term m δ) (1 / (1 - δ) ^ m) := by
  cases m with
  | zero =>
    have he : term 0 δ = fun k => if k = 0 then 1 else 0 := by
      funext k
      cases k <;> simp [term_eq]
    rw [he, pow_zero, div_one]
    exact hasSum_ite_eq _ _
  | succ m =>
    have he : term (m+1) δ = fun k => ↑((k + m).choose m) * δ ^ k := by
      funext k
      rw [term_eq, Nat.multichoose_eq, show m+1+k-1 = k+m by omega, Nat.choose_symm_add]
    rw [he]
    exact hasSum_choose_mul_geometric_of_norm_lt_one m h

/-- Error after keeping all degrees from zero to K. -/
theorem inverse_tail (K : ℕ) (h : ‖δ‖ < 1) (small : m * ‖δ‖ ≤ 1 / 2) :
    ‖1 / (1 - δ) ^ m - ∑ k ∈ range (K+1), term m δ k‖ ≤ 2 * (m * ‖δ‖) ^ (K+1) := by
  have hs := (hasSum_nat_add_iff' (K+1)).mpr (inverse_series m h)
  have hg := (hasSum_geometric_of_lt_one (show 0 ≤ m * ‖δ‖ by positivity)
    (by linarith)).mul_right ((m * ‖δ‖) ^ (K+1))
  refine (hs.norm_le_of_bounded hg ?_).trans ?_
  · intro j
    rw [← pow_add]
    exact term_norm _ _ _
  · exact mul_le_mul_of_nonneg_right
      ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) (by positivity)

/-- The ceiling K = ceil(P/p) suffices for error 2⁻ᴾ if m‖δ‖ ≤ 2⁻ᵖ. -/
theorem inverse_tail_dyadic {p : ℕ} (h : ‖δ‖ < 1) (hp : 0 < p) (hK : P ≤ p*K)
    (small : m * ‖δ‖ ≤ 1 / 2 ^ p) :
    ‖1 / (1 - δ) ^ m - ∑ k ∈ range (K+1), term m δ k‖ ≤ 1 / 2 ^ P := by
  have hpow : (2 : ℝ) ≤ 2 ^ p := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hp
  refine (inverse_tail K h (small.trans (by gcongr))).trans ?_
  calc
    _ ≤ 2 * (1 / (2 : ℝ) ^ p) ^ (K+1) := by gcongr
    _ ≤ _ := by
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, ← pow_mul,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        show (2 : ℝ) * 2 ^ P = 2 ^ (P+1) by rw [pow_succ']]
      apply pow_le_pow_right₀ (by norm_num)
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Bernoulli's inequality controls all inverse powers needed in the telescoping sum. -/
theorem inverse_power_norm (h : ‖δ‖ < 1) (small : m * ‖δ‖ ≤ 1 / 2) (hk : k ≤ m) :
    ‖((1 - δ)⁻¹) ^ k‖ ≤ 2 := by
  have base : 1 - ‖δ‖ ≤ ‖1 - δ‖ := by simpa using norm_sub_norm_le (1 : ℂ) δ
  have lower : (1 : ℝ) / 2 ≤ ‖1 - δ‖ ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (sub_nonneg.mpr h.le) base k)
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) k)
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
    nlinarith [norm_nonneg δ]
  rw [inv_pow, norm_inv, norm_pow, inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

/-- Stability of the inverse under rounding. We use a finite telescoping
sum, which also handles the complex-valued polynomial in Appendix M. -/
theorem inverse_rounding {ε : ℂ} (hδ : ‖δ‖ < 1) (hε : ‖ε‖ < 1)
    (sδ : m * ‖δ‖ ≤ 1 / 2) (sε : m * ‖ε‖ ≤ 1 / 2) :
    ‖1 / (1 - δ) ^ m - 1 / (1 - ε) ^ m‖ ≤ 4 * m * ‖δ - ε‖ := by
  have hd : 1 - δ ≠ 0 := sub_ne_zero.mpr (by rintro h; rw [← h, norm_one] at hδ; exact hδ.false)
  have he : 1 - ε ≠ 0 := sub_ne_zero.mpr (by rintro h; rw [← h, norm_one] at hε; exact hε.false)
  let x := (1 - δ)⁻¹
  let y := (1 - ε)⁻¹
  have diff : x - y = x * y * (δ - ε) := by
    unfold x y
    field_simp
    ring
  have tel : 1 / (1 - δ) ^ m - 1 / (1 - ε) ^ m =
      ∑ i ∈ range m, x ^ (i+1) * y ^ (m-1-i+1) * (δ - ε) := by
    rw [one_div, one_div, ← inv_pow, ← inv_pow, ← geom_sum₂_mul x y, diff, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ, pow_succ]
    ring
  rw [tel]
  calc
    _ ≤ ∑ _ ∈ range m, 2 * 2 * ‖δ - ε‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j hj
      rw [mem_range] at hj
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (inverse_power_norm hδ sδ (by omega)) (inverse_power_norm hε sε (by omega))
          (norm_nonneg _) (by norm_num)) (norm_nonneg _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_range]; ring

/-- Exactly 63 outcomes of the fresh register pass the prefix comparison. -/
theorem prefix_count {b w : ℕ} (h : w + 6 ≤ b) :
    ((range (2 ^ (b-w))).filter (· < 63)).card = 63 := by
  have hn : 63 ≤ 2 ^ (b-w) := le_trans (show 63 ≤ 2 ^ 6 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hf : (range (2 ^ (b-w))).filter (· < 63) = range 63 := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [hf, card_range]

/-- The inverse-weight identity, including the probability of the positive-degree branch. -/
theorem prefix_weight {b w : ℕ} (h : w + 6 ≤ b) :
    (1 : ℝ) / 64 * (1 / 2 ^ w) *
      (((range (2 ^ (b-w))).filter (· < 63)).card / (2 : ℝ) ^ (b-w)) = 63 / 64 * (1 / 2 ^ b) := by
  rw [prefix_count h, show (2 : ℝ)^b = 2 ^ w * 2 ^ (b-w) by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]]
  push_cast
  ring

end UnitaryQFT.Inverse
