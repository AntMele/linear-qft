import UnitaryQFT.Precision.Wires

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! Each H marks its wire and each CNOT marks its target. The two
bounds on the number of powers of √2 are proved in the same induction. -/

variable {n : ℕ}

def tag : Gate n → Option (Fin n)
  | .H i => some i
  | .T _ => none
  | .CNOT _ j _ => some j

def marks (l : List (Gate n)) := l.filterMap tag
def wires (l : List (Gate n)) := (marks l).toFinset

/-- S contains the tested wire and all marks already passed while
propagating backwards. Each wire in d carries one pending T. -/
def budget (l : List (Gate n)) (d S : Finset (Fin n)) : ℕ :=
  min (l.length + d.card - (marks l).length)
    ((marks l).length + S.card - (wires l ∪ S).card)

theorem count_marks (l : List (Gate n)) : (marks l).length ≤ l.length :=
  List.length_filterMap_le _ _

theorem cover_marks (l : List (Gate n)) (S : Finset (Fin n)) :
    (wires l ∪ S).card ≤ (marks l).length + S.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (List.toFinset_card_le _) _)

theorem mark_T (l : List (Gate n)) (i : Fin n) : marks (l ++ [.T i]) = marks l := by
  simp [marks,tag]

theorem mark_last {g : Gate n} {i : Fin n} (hg : tag g = some i) (l : List (Gate n)) :
    marks (l ++ [g]) = marks l ++ [i] := by simp [marks,hg]

theorem budget_T (l : List (Gate n)) (i : Fin n) (d S d' : Finset (Fin n))
    (h : d'.card ≤ d.card + 1) : budget l d' S ≤ budget (l ++ [.T i]) d S := by
  simp only [budget,wires,mark_T,List.length_append,List.length_cons,List.length_nil]
  omega

theorem budget_mark {g : Gate n} {i : Fin n} (hg : tag g = some i)
    (l : List (Gate n)) (d S : Finset (Fin n)) :
    budget l d (insert i S) ≤ budget (l ++ [g]) d S := by
  have he : wires (l ++ [g]) ∪ S = wires l ∪ insert i S := by
    ext x; simp [wires,mark_last hg]
  have hc := Finset.card_insert_le i S
  simp only [budget,he,mark_last hg,List.length_append,List.length_cons,List.length_nil]
  omega

theorem budget_spend {g : Gate n} {i : Fin n} (hg : tag g = some i)
    (l : List (Gate n)) {d S : Finset (Fin n)} (hd : i ∉ d) (hi : i ∈ S) :
    budget l d (insert i S) + 1 ≤ budget (l ++ [g]) (insert i d) S := by
  have he : wires (l ++ [g]) ∪ S = wires l ∪ S := by
    ext x; simp [wires,mark_last hg]
    grind
  have hm := count_marks l
  have hc := cover_marks l S
  simp only [budget,insert_eq_of_mem hi,he,mark_last hg,List.length_append,List.length_cons,
    List.length_nil,card_insert_of_notMem hd]
  omega

/-- The factor 2 comes from taking the smaller of the T count and the
number of intervals. Only the tested wire needs a final interval. -/
theorem budget_bound (l : List (Gate n)) (i : Fin n) :
    2 * budget l ∅ {i} + (wires l).card ≤ l.length + 1 := by
  have hm := count_marks l
  have hc := cover_marks l {i}
  have hw : (wires l).card ≤ (wires l ∪ {i}).card := card_le_card subset_union_left
  simp only [budget,card_empty,card_singleton] at *
  omega

theorem fixed_outside (l : List (Gate n)) (x y : Bits n) (h : run l y x ≠ 0) (i : Fin n)
    (hi : i ∉ wires l) : y i = x i := by
  induction l generalizing x y with
  | nil =>
    rw [run,Matrix.one_apply] at h
    split at h
    · next e => exact congrFun e i
    · contradiction
  | cons g l ih =>
    rw [run,Matrix.mul_apply] at h
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
    have hu : i ∉ wires l := by
      intro hm; apply hi
      cases g <;> simp [wires,marks,tag] at hm ⊢ <;> tauto
    rw [ih _ _ h₁ hu]
    cases g with
    | H j =>
      have hn : i ≠ j := by intro e; subst i; simp [wires,marks,tag] at hi
      simp only [Gate.matrix,Matrix.of_apply] at h₂
      split at h₂
      · next e => exact (congrFun e i).trans (Function.update_of_ne hn _ _)
      · contradiction
    | T j =>
      simp only [Gate.matrix,Matrix.diagonal_apply] at h₂
      split at h₂
      · next e => exact congrFun e i
      · contradiction
    | CNOT j k hjk =>
      have hn : i ≠ k := by intro e; subst i; simp [wires,marks,tag] at hi
      simp only [Gate.matrix,Matrix.of_apply] at h₂
      split at h₂
      · next e => exact (congrFun e i).trans (Function.update_of_ne hn _ _)
      · contradiction

end UnitaryQFT.Precision
