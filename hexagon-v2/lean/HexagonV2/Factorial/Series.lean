import HexagonV2.Factorial.Keys

/-!
# Grouping independent geometric series by total degree

For each length we sum the weights of the weakly increasing lists.
Splitting according to the first letter gives the geometric factor for
one letter, without needing a separate register for its multiplicity.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

/-- The complete homogeneous polynomial of degree `J` in the weights `a`. -/
def weak (a : Fin k → ℂ) (J : ℕ) : ℂ :=
  ∑ s : Fin J → Fin k with Monotone s, ∏ i, a (s i)

@[simp] theorem weak_zero (a : Fin k → ℂ) : weak a 0 = 1 := by
  simp [weak, Monotone]

@[simp] theorem weak_empty (a : Fin 0 → ℂ) (J : ℕ) : weak a (J+1) = 0 := by
  letI : IsEmpty (Fin (J+1) → Fin 0) := ⟨fun s => Fin.elim0 (s 0)⟩
  simp [weak]

private def prepend (s : Fin J → Fin (k+1)) : Fin (J+1) → Fin (k+1) :=
  Fin.cons (α := fun _ => Fin (k+1)) 0 s

private theorem prepend_mono {s : Fin J → Fin (k+1)} (hs : Monotone s) :
    Monotone (prepend s) := by
  intro u v huv
  cases u using Fin.cases with
  | zero => simp [prepend]
  | succ u =>
    cases v using Fin.cases with
    | zero => simp at huv
    | succ v => simpa [prepend] using hs (Fin.succ_le_succ_iff.mp huv)

private theorem starts_zero (a : Fin (k+1) → ℂ) (J : ℕ) :
    (∑ s ∈ {s : Fin (J+1) → Fin (k+1) | Monotone s} with s 0 = 0, ∏ i, a (s i)) =
    a 0 * weak a J := by
  symm
  rw [weak, mul_sum]
  refine sum_bij (fun s _ => prepend s) ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, prepend_mono (mem_filter.mp hs).2⟩,
      by simp [prepend]⟩
  · intro s _ t _ h
    exact funext fun i => by simpa [prepend] using congrFun h i.succ
  · intro t ht
    obtain ⟨ht', h0⟩ := mem_filter.mp ht
    refine ⟨Fin.tail t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact fun _ _ h => (mem_filter.mp ht').2 (Fin.succ_le_succ_iff.mpr h)
    · simpa [prepend, h0] using Fin.cons_self_tail t
  · intro s _
    dsimp only
    rw [Fin.prod_univ_succ (fun i => a (prepend s i))]
    simp [prepend]

private theorem starts_succ (a : Fin (k+1) → ℂ) (J : ℕ) :
    (∑ s ∈ {s : Fin (J+1) → Fin (k+1) | Monotone s} with ¬s 0 = 0, ∏ i, a (s i)) =
    weak (fun i => a i.succ) (J+1) := by
  symm
  unfold weak
  refine sum_bij (fun s _ i => (s i).succ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun _ _ h =>
      Fin.succ_le_succ_iff.mpr ((mem_filter.mp hs).2 h)⟩, Fin.succ_ne_zero _⟩
  · intro s _ t _ h
    exact funext fun i => Fin.succ_injective _ (congrFun h i)
  · intro t ht
    obtain ⟨ht', h0⟩ := mem_filter.mp ht
    have hm := (mem_filter.mp ht').2
    have hp (i) : t i ≠ 0 := ne_of_gt ((lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h0)).trans_le
      (hm (Fin.zero_le i)))
    refine ⟨fun i => (t i).pred (hp i), mem_filter.mpr ⟨mem_univ _, ?_⟩,
      funext fun i => Fin.succ_pred _ _⟩
    intro i l h
    apply Fin.succ_le_succ_iff.mp
    simpa only [Fin.succ_pred] using hm h

theorem weak_succ (a : Fin (k+1) → ℂ) (J : ℕ) :
    weak a (J+1) = a 0 * weak a J + weak (fun i => a i.succ) (J+1) := by
  rw [← starts_zero, ← starts_succ, sum_filter_add_sum_filter_not]
  rfl

theorem weak_bound {a : Fin k → ℂ} {b : ℝ} (hb : 0 ≤ b) (ha : ∀ i, ‖a i‖ ≤ b) (J : ℕ) :
    ‖weak a J‖ ≤ ((k:ℝ) * b)^J := by
  unfold weak
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ {s : Fin J → Fin k | Monotone s}, b^J := by
      refine sum_le_sum fun s _ => ?_
      rw [norm_prod]
      simpa only [prod_const, card_univ, Fintype.card_fin] using
        (prod_le_prod (s:=univ) (f:=fun i => ‖a (s i)‖) (g:=fun _ => b)
          (fun i _ => norm_nonneg _) (fun i _ => ha (s i)))
    _ ≤ ∑ _s : Fin J → Fin k, b^J := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simp [mul_pow]

theorem weak_summable {a : Fin k → ℂ} {b : ℝ} (hb : 0 ≤ b) (ha : ∀ i, ‖a i‖ ≤ b)
    (h : (k : ℝ)*b < 1) : Summable (weak a) :=
  .of_norm_bounded (summable_geometric_of_lt_one (by positivity) h) (weak_bound hb ha)

/-- Summing all lengths gives precisely the product of the geometric factors. -/
theorem weak_hasSum {a : Fin k → ℂ} {b : ℝ} (hb : 0 ≤ b) (ha : ∀ i, ‖a i‖ ≤ b)
    (h : (k : ℝ)*b < 1) : HasSum (weak a) (∏ i, (1 - a i)⁻¹) := by
  have hs := weak_summable hb ha h
  suffices (∑' J, weak a J) = ∏ i, (1 - a i)⁻¹ by
    exact this ▸ hs.hasSum
  induction k with
  | zero =>
    rw [hs.tsum_eq_zero_add]
    simp
  | succ k ih =>
    have h' : (k : ℝ)*b < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) hb) h
    let a' : Fin k → ℂ := fun i => a i.succ
    have ha' (i) : ‖a' i‖ ≤ b := ha i.succ
    have hs' := weak_summable hb ha' h'
    have h0 : 1 - a 0 ≠ 0 := by
      have hb' : b < 1 := by rw [Nat.cast_succ, add_mul, one_mul] at h; nlinarith
      exact sub_ne_zero.mpr (fun he => by simpa [← he] using (ha 0).trans_lt hb')
    have he : (∑' J, weak a J) = a 0 * (∑' J, weak a J) + ∑' J, weak a' J := by
      conv_lhs => rw [hs.tsum_eq_zero_add]
      rw [hs'.tsum_eq_zero_add, weak_zero, weak_zero]
      simp_rw [weak_succ a]
      rw [Summable.tsum_add (hs.mul_left _) ((summable_nat_add_iff 1).mpr hs'),
        tsum_mul_left]
      change (1 + (_ + ∑' J, weak a' (J+1))) = _
      ring
    rw [Fin.prod_univ_succ, ← ih ha' h' hs', ← div_eq_inv_mul, eq_div_iff h0]
    linear_combination he

end HexagonV2.Factorial
