import HexagonV2.Checks.Distance

/-!
# Counting false comparisons

A transcript records one bit per comparison, true for disagreement.
If the threshold rule is wrong, at least t+1 comparisons reported the
wrong answer. Independence makes each such transcript unlikely.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

def count (u : J → Bool) := (univ.filter (fun j => u j = true)).card

def truth (x y : J → Word s) : J → Bool := fun j => decide (x j ≠ y j)

theorem truth_count (x y : J → Word s) : count (truth x y) = (errors x y).card := by
  simp [count,truth,errors]

theorem count_triangle (u v : J → Bool) :
    count u ≤ count v + (errors u v).card := by
  classical
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro j hj
  have hu := (mem_filter.mp hj).2
  by_cases hv : v j = true
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [hu]; exact Ne.symm hv⟩)

theorem errors_comm {A : Type} [DecidableEq A] (x y : J → A) :
    errors x y = errors y x := by ext; simp [errors,ne_comm]

theorem decision {E : Matrix J I ℤ} (h : separates E s t) (x y : I → Word s)
    (u : J → Bool) (hu : (errors u (truth (encode E x) (encode E y))).card ≤ t) :
    count u ≤ t ↔ x = y := by
  constructor
  · intro hn
    by_contra he
    have hc := count_triangle (truth (encode E x) (encode E y)) u
    rw [truth_count,errors_comm _ u] at hc
    have := h x y he
    omega
  · intro he
    subst y
    have hc := count_triangle u (truth (encode E x) (encode E x))
    rw [truth_count,show errors (encode E x) (encode E x) = ∅ by simp [errors],
      card_empty,zero_add] at hc
    exact hc.trans hu

/-- p is the probability that a comparison reports agreement. -/
def probability (p : ℝ) (b : Bool) := if b then 1-p else p

def law (p : J → ℝ) (u : J → Bool) : ℝ := ∏ j, probability (p j) (u j)

variable [DecidableEq J]

def threshold (t : ℕ) (p : J → ℝ) := ∑ u, if count u ≤ t then law p u else 0

theorem law_sum (p : J → ℝ) : ∑ u, law p u = 1 := by
  classical
  unfold law
  rw [← Fintype.prod_sum (fun (j : J) (b : Bool) => probability (p j) b)]
  apply prod_eq_one
  intro j _
  simp [probability]

theorem prob_mem {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    probability p b ∈ Set.Icc (0:ℝ) 1 := by
  cases b <;> simp only [probability,Set.mem_Icc,if_true,Bool.false_eq_true,if_false] <;>
    constructor <;> linarith [h.1,h.2]

theorem threshold_mem (t : ℕ) {p : J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) :
    threshold t p ∈ Set.Icc (0:ℝ) 1 := by
  have hn (u) : 0 ≤ law p u := prod_nonneg (fun j _ => (prob_mem (hp j) _).1)
  unfold threshold
  constructor
  · apply sum_nonneg; intro u _; split; exact hn u; exact le_rfl
  · refine le_trans ?_ (law_sum p).le
    apply sum_le_sum; intro u _; split; exact le_rfl; exact hn u

omit [DecidableEq J] in
theorem law_bound {p : J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) 1) (v : J → Bool)
    (he : ∀ j b, b ≠ v j → probability (p j) b ≤ δ)
    (u : J → Bool) (hu : t < (errors u v).card) : law p u ≤ δ^(t+1) := by
  calc
    _ ≤ ∏ j, if u j ≠ v j then δ else 1 := by
      refine prod_le_prod (fun j _ => (prob_mem (hp j) _).1) ?_
      intro j _
      split
      · exact he _ _ (by assumption)
      · exact (prob_mem (hp j) _).2
    _ = δ^(errors u v).card := by rw [← prod_filter,prod_const]; rfl
    _ ≤ _ := pow_le_pow_of_le_one hδ.1 hδ.2 hu

end HexagonV2.Checks
