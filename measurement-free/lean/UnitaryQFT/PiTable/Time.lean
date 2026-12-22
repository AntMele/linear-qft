import UnitaryQFT.PiTable.Compute

/-! A single shared table is enough for all the data slots. Including division, the two trees take quasilinear classical time. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

theorem price_root (p : ℕ) : time (extent p p) 17 ≤ (64*6^17)*time p 18 := by
  refine (price_level (le_refl p) 17).trans_eq ?_
  unfold time;rw [mul_assoc]

theorem width_le (p : ℕ) : 2^p ≤ time p 18 := Nat.le_mul_of_pos_right _ (by positivity)

theorem arc_budget :
    ∃ B : ℕ, ∀ p b, (arc p b).cost ≤ B*time p 18 := by
  obtain ⟨A,hA⟩ := tree_time
  obtain ⟨C,hC⟩ := multiply_budget
  obtain ⟨E,hE⟩ := divide_budget
  obtain ⟨F,hF⟩ := scan_bound
  refine ⟨A+(C+E+8*F)*(64*6^17),fun p b => ?_⟩
  let a := extent p p
  let z := (tree p b p 0).out
  have hw : 2^a+1 ≤ 2*time a 17 := by
    have hu := raise a (by decide : 0 ≤ 17)
    rw [time,pow_zero,mul_one] at hu
    have : 0 < 2^a := by positivity
    omega
  have hs := (hF _).trans (Nat.mul_le_mul_left _ hw)
  have he : (multiply a z.odd z.scale).cost ≤ C*time a 17 := by
    refine (hC a z.odd z.scale).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (raise a (by decide))
  unfold arc
  dsimp only
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hA p b) he)
    (hE a ..)) (Nat.mul_le_mul_left 4 hs)).trans ?_
  calc
    _ = A*time p 18 + (C+E+8*F)*time a 17 := by ring
    _ ≤ _ := by
      rw [add_mul A, mul_assoc (C+E+8*F)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (price_root p)) _

theorem compute_budget : ∃ C : ℕ, ∀ p, (compute p).cost ≤ C*time p 18 := by
  obtain ⟨B,hB⟩ := arc_budget
  obtain ⟨A,hA⟩ := scan_bound
  refine ⟨2*B+10*A,fun p => ?_⟩
  have h : 2^p+3+1 ≤ 5*time p 18 := by
    have := width_le p
    have : 0 < 2^p := by positivity
    omega
  exact (Nat.add_le_add (Nat.add_le_add (hB p 2) (hB p 3)) (Nat.mul_le_mul_left 2
    ((hA _).trans (Nat.mul_le_mul_left _ h)))).trans_eq (by ring)

theorem verified : ∃ C : ℕ, ∀ p,
    (compute p).out < 2^(2^p) ∧
    0 ≤ π/4 - ((compute p).out:ℝ)/2^(2^p) ∧
    π/4 - ((compute p).out:ℝ)/2^(2^p) ≤ 2/2^(2^p) ∧
    (compute p).cost ≤ C*quasi 18 (2^p) := by
  obtain ⟨C,hC⟩ := compute_budget
  refine ⟨C,fun p => ⟨fits p,sub_nonneg.mpr (result p).1,?_,
    (hC p).trans (Nat.mul_le_mul_left _ (quasi_at ..))⟩⟩
  linarith [(result p).2]

end UnitaryQFT.Preprocessing.PiTable
