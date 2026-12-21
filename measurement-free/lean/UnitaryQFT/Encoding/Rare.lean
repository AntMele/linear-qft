import UnitaryQFT.Encoding.Rows
import UnitaryQFT.Encoding.SparseBound

/-! The three groups have enough independent pivot bits to pay for
the signed sum. The two support counts and the cost of the compensating
shifts are included in the budget. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {s t k n a : ℕ}

theorem count_budget (hk : 0 < k) (hj : Fintype.card J ≤ n*k)
    (hu : Fintype.card K ≤ n*k) (hs : 3*s ≤ 2^a)
    (Z : Finset J) (hz : 3*(n+k*t)+a+t ≤ Z.card) :
    (supports t J).card * (3 * s * toll t K) * (small t Z).card ≤ 2^Z.card := by
  have hd := small_bound hk t n hj
  have ha : (supports t J).card ≤ 2^(n+k*t) := by
    refine le_trans (card_le_card ?_) hd
    exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have hb : (small t Z).card ≤ 2^(n+k*t) := by
    refine le_trans (card_le_card ?_) hd
    exact fun _ h => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(mem_filter.mp h).2⟩
  have hc : toll t K ≤ 2^(n+k*t) * 2^t := by
    calc
      _ ≤ ∑ _ ∈ small t (univ : Finset K), 2^t := by
        exact sum_le_sum fun u h => Nat.pow_le_pow_right (by decide) (mem_filter.mp h).2
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (small_bound hk t n hu)
  refine (Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.mul_le_mul hs hc)) hb).trans ?_
  simp only [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {R O : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype O] [DecidableEq O] {d : ℕ} {η : ℝ}

theorem grouped_rare {A : Matrix O (Group R) ℤ} (ha : Distance η A)
    (hl : Fintype.card O ≤ d * Fintype.card (Group R)) (hd : 1 ≤ d)
    (hk : 0 < k) (hj : Fintype.card (Groups R) ≤ n*k)
    (hu : Fintype.card K ≤ n*k) (hs : 3*s ≤ 2^a)
    (hb : (((3*(n+k*t)+a+t)*(2*d) : ℕ) : ℝ) ≤ η * Fintype.card (Group R)) :
    Rare s t K (allGroups A) (repeatRows (repeatNext (cyclic R O))) (occupied A) := by
  apply rare_of_pivots (fun S _ => occupied_toggle A S)
  intro S hS
  have hh := occupied_size ha hl (mem_filter.mp hS).2.1
  apply count_budget hk hj hu hs
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*d)
  exact_mod_cast hb.trans hh

end UnitaryQFT.Encoding
