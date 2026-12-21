import UnitaryQFT.Product.BaseGraph
import UnitaryQFT.Product.Rectangles

/-! Appendix H. A complex edge weight of norm at most one contributes
at most one to each incident row and column. The rectangular sums
of this matrix are exactly the sums used to select the shifts. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Base
open Finset
open scoped Classical Real

variable {I : Type} [Fintype I] {h p : ℕ} [NeZero p]
  (σ : Fin h → Equiv.Perm I) (q : I × Fin h → ℂ)

def weighted (v u : I) := ∑ j, if σ j v = u then q (v,j) else 0

theorem rectangle (U V : Finset I) :
    ∑ v ∈ V, ∑ u ∈ U, weighted σ q v u = ∑ z ∈ edges σ U V, q z := by
  rw [sum_edges]
  refine sum_congr rfl fun v _ => ?_
  unfold weighted
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp

theorem apply_weighted (x : I → ℂ) (v : I) :
    ∑ u, weighted σ q v u * x u = ∑ j, q (v,j) * x (σ j v) := by
  simp only [weighted,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [Fintype I] in
theorem entry_bound (hq : ∀ z, ‖q z‖ ≤ 1) (v u : I) :
    ‖weighted σ q v u‖ ≤ ∑ j, if σ j v = u then (1:ℝ) else 0 := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  split
  · exact hq _
  · simp

theorem rows (hq : ∀ z, ‖q z‖ ≤ 1) (v : I) : ∑ u, ‖weighted σ q v u‖ ≤ h := by
  refine (sum_le_sum fun u _ => entry_bound σ q hq v u).trans_eq ?_
  rw [sum_comm]
  simp

theorem cols (hq : ∀ z, ‖q z‖ ≤ 1) (u : I) : ∑ v, ‖weighted σ q v u‖ ≤ h := by
  refine (sum_le_sum fun v _ => entry_bound σ q hq v u).trans_eq ?_
  rw [sum_comm]
  simp [Equiv.apply_eq_iff_eq_symm_apply]

def characters (s : I × Fin h → ZMod p) (k : ZMod p) (e : I × Fin h) :=
  ZMod.stdAddChar (-(s e*k))

omit [Fintype I] in
theorem char_bound (s : I × Fin h → ZMod p) (k : ZMod p) (e : I × Fin h) :
    ‖characters s k e‖ ≤ 1 := by simp [characters,ZMod.stdAddChar_apply]

theorem Good.shifted [Nonempty I] (hg : Good σ) (hp : p ≤ 2^(Fintype.card I)) :
    ∃ s : I × Fin h → ZMod p, ∀ k : ZMod p, k ≠ 0 → ∀ V U : Finset I,
      let z := ∑ v ∈ V, ∑ u ∈ U, weighted σ (characters s k) v u
      let a := 18 * √(h:ℝ) * √((V.card:ℝ)*U.card)
      |z.re| ≤ a ∧ |z.im| ≤ a := by
  obtain ⟨s,hs⟩ := Sample.rectangular_shifts Fintype.card_pos hp h (edges σ) (hg.edges_bound σ)
  refine ⟨s,fun k hk V U => ?_⟩
  dsimp only
  rw [rectangle,mul_assoc,← Real.sqrt_mul (by positivity),mul_comm (V.card:ℝ),← mul_assoc]
  exact hs U V k hk

end UnitaryQFT.Product.Cyclic.Base
