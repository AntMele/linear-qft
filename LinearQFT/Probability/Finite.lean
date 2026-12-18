import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
Finite probability measures with explicit weights. A product law is used
only for independent preparations. Events within a single copy may depend
on the entire copy.
-/

noncomputable section
namespace LinearQFT
open Finset
open scoped Classical

structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def prob (P : Law A) (E : A → Prop) : ℝ := ∑ a, if E a then P.mass a else 0
def expect (P : Law A) (f : A → ℝ) : ℝ := ∑ a, P.mass a * f a

theorem prob_nonneg (P : Law A) (E : A → Prop) : 0 ≤ P.prob E :=
  sum_nonneg fun a _ => ite_nonneg (P.nonneg a) le_rfl

theorem prob_le_one (P : Law A) (E : A → Prop) : P.prob E ≤ 1 := by
  refine le_trans (sum_le_sum ?_) P.total.le
  intro a _
  split
  · exact le_rfl
  · exact P.nonneg a

theorem prob_mono (P : Law A) {E F : A → Prop} (h : ∀ a, E a → F a) :
    P.prob E ≤ P.prob F := by
  apply sum_le_sum
  intro a _
  by_cases e : E a
  · simp [e, h a e]
  · simp only [if_neg e]
    exact ite_nonneg (P.nonneg a) le_rfl

theorem prob_congr (P : Law A) {E F : A → Prop} (h : ∀ a, E a ↔ F a) :
    P.prob E = P.prob F := by
  rw [show E = F from funext (fun a => propext (h a))]

theorem prob_not (P : Law A) (E : A → Prop) :
    P.prob (fun a => ¬ E a) = 1 - P.prob E := by
  rw [← P.total, prob, prob, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : E a <;> simp [h]

theorem union (P : Law A) (E : I → A → Prop) :
    P.prob (fun a => ∃ i, E i a) ≤ ∑ i, P.prob (E i) := by
  unfold prob
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_le_sum
  intro a _
  have hn (i : I) (_ : i ∈ univ) : 0 ≤ if E i a then P.mass a else 0 :=
    ite_nonneg (P.nonneg a) le_rfl
  split
  · next h =>
      obtain ⟨i,hi⟩ := h
      simpa only [if_pos hi] using (single_le_sum hn (mem_univ i))
  · exact sum_nonneg hn

theorem union_two (P : Law A) (E F : A → Prop) :
    P.prob (fun x => E x ∨ F x) ≤ P.prob E + P.prob F := by
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : E x <;> by_cases k : F x <;> simp [h, k, P.nonneg x]

def product (P : Law A) (Q : Law B) : Law (A × B) where
  mass x := P.mass x.1 * Q.mass x.2
  nonneg x := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Q.total, mul_one, P.total]

theorem product_left (P : Law A) (Q : Law B) (E : A → Prop) :
    (P.product Q).prob (fun a => E a.1) = P.prob E := by
  rw [prob, Fintype.sum_prod_type, prob]
  apply sum_congr rfl
  intro a _
  by_cases h : E a <;> simp [product, h, ← mul_sum, Q.total]

theorem product_right (P : Law A) (Q : Law B) (E : B → Prop) :
    (P.product Q).prob (fun a => E a.2) = Q.prob E := by
  rw [prob, Fintype.sum_prod_type, sum_comm, prob]
  apply sum_congr rfl
  intro b _
  by_cases h : E b <;> simp [product, h, ← sum_mul, P.total]

def iid (P : Law A) (I : Type) [Fintype I] [DecidableEq I] : Law (I → A) where
  mass x := ∏ i, P.mass (x i)
  nonneg x := prod_nonneg (fun _ _ => P.nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun (_ : I) a => P.mass a)]
    simp [P.total]

variable [DecidableEq I]

theorem factor (P : Law A) (f : I → A → ℝ) :
    (P.iid I).expect (fun x => ∏ i, f i (x i)) = ∏ i, P.expect (f i) := by
  unfold expect
  rw [Fintype.prod_sum (fun i a => P.mass a * f i a)]
  simp [iid, prod_mul_distrib]

theorem marginal (P : Law A) (i : I) (E : A → Prop) :
    (P.iid I).prob (fun x => E (x i)) = P.prob E := by
  let f : I → A → ℝ := fun j x => if j = i then (if E x then 1 else 0) else 1
  have he := P.factor f
  have hm (j : I) : P.expect (f j) = if j = i then P.prob E else 1 := by
    by_cases h : j = i
    · simp [expect, f, prob, h, mul_ite]
    · simp [expect, f, h, P.total]
  simp only [hm, prod_ite_eq', mem_univ, ite_true] at he
  rw [← he, expect, prob]
  apply sum_congr rfl
  intro x _
  simp [f, mul_ite]

end Law
end LinearQFT
