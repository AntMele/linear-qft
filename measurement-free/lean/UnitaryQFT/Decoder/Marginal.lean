import UnitaryQFT.Decoder.Group

/-! The restriction to a group has a product law even when the
error probabilities vary between physical positions. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem selected_mass (P : I → Law Bool) (a : J ↪ I) (y : J → Bool) :
    (independent P).prob (fun e => e ∘ a = y) =
      (independent (P ∘ a)).mass y := by
  let f (i : I) (b : Bool) : ℝ := if ∀ j, a j = i → b = y j then 1 else 0
  have ha (j : J) : (P (a j)).expect (f (a j)) = (P (a j)).mass (y j) := by
    have eq (b : Bool) : f (a j) b = if b = y j then 1 else 0 := by
      simp [f]
    rw [Law.expect]
    simp_rw [eq]
    simp
  have hb (i : I) (hi : i ∉ univ.image a) : (P i).expect (f i) = 1 := by
    have hm (j : J) : a j ≠ i := fun h => hi (mem_image.mpr ⟨j,mem_univ _,h⟩)
    simp only [Law.expect,f,hm,false_implies,implies_true,if_true,mul_one,(P i).total]
  calc
    _ = (independent P).expect (fun e => ∏ i, f i (e i)) := by
      unfold Law.prob Law.expect
      refine sum_congr rfl fun e _ => ?_
      dsimp only
      split
      next h =>
        rw [prod_eq_one (fun i _ => show f i (e i) = 1 by
          apply if_pos
          rintro j rfl
          exact congrFun h j),mul_one]
      next h =>
        obtain ⟨j,hj⟩ := Function.ne_iff.mp h
        have hz : f (a j) (e (a j)) = 0 := if_neg (fun hu => hj (hu j rfl))
        rw [prod_eq_zero (mem_univ (a j)) hz,mul_zero]
    _ = ∏ i, (P i).expect (f i) := Seed.factor_mean P f
    _ = ∏ i ∈ univ.image a, (P i).expect (f i) :=
      (prod_subset (subset_univ _) (fun i _ hi => hb i hi)).symm
    _ = _ := by
      rw [prod_image a.injective.injOn]
      exact prod_congr rfl fun i _ => ha i

theorem selected_prob (P : I → Law Bool) (a : J ↪ I) (bad : (J → Bool) → Prop) :
    (independent P).prob (fun e => bad (e ∘ a)) = (independent (P ∘ a)).prob bad := by
  conv_rhs => rw [Law.prob]
  simp_rw [← selected_mass P a]
  unfold Law.prob
  simp only [ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single_of_mem (e ∘ a) (mem_univ _) _]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]

end UnitaryQFT.Voting
