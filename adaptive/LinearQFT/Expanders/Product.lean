import LinearQFT.Expanders.Seed

/-! Different positions of a label give independent walks from a common starting point. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]

theorem average_one (i : I) (f : X → ℝ) (g : (I → X) → ℝ) (v : ℝ)
    (hf : ∑ x, f x = Fintype.card X * v)
    (hg : ∀ a b, (∀ j, j ≠ i → a j = b j) → g a = g b) :
    ∑ a, f (a i) * g a = v * ∑ a, g a := by
  let e := (Equiv.piSplitAt i (fun _ => X)).symm
  let x := Classical.arbitrary X
  have he (y : X) (z : {j // j ≠ i} → X) : g (e (y,z)) = g (e (x,z)) := by
    apply hg
    intro j hj
    simp [e,Equiv.piSplitAt_symm_apply,hj]
  have hx (y : X) (z : {j // j ≠ i} → X) : e (y,z) i = y := by
    simp [e,Equiv.piSplitAt_symm_apply]
  rw [← Equiv.sum_comp e (fun a => f (a i) * g a),← Equiv.sum_comp e g,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [he,hx,← mul_sum,← sum_mul,hf,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem independent {i j : I} (h : i ≠ j) (f g : X → ℝ) (v w : ℝ)
    (hf : ∑ x, f x = Fintype.card X * v) (hg : ∑ x, g x = Fintype.card X * w) :
    ∑ a : I → X, f (a i) * g (a j) = Fintype.card (I → X) * (v*w) := by
  rw [average_one i f (fun a => g (a j)) _ hf (fun a b ha => congrArg g (ha j h.symm))]
  have hh := average_one j g (fun _ => 1) _ hg (fun _ _ _ => rfl)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at hh
  rw [hh]
  ring

end

variable {p r : ℕ}

def endpoint (j : Axis) (z : Column p r) : Point p := walk p (z.2 j) z.1

theorem pair_walks {i j : Axis} (h : i ≠ j) (U V : Finset (Point p)) (r : ℕ) :
    ∑ z : Column p r, hit U (endpoint i z) * hit V (endpoint j z) =
      slots r * (∑ x, iterate (hit U) r x * iterate (hit V) r x) := by
  letI : Nonempty (Path r) := ⟨fun _ => .stay false⟩
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro x _
  refine independent h (fun a : Path r => hit U (walk p a x))
    (fun a : Path r => hit V (walk p a x)) _ _ ?_ ?_ <;>
    simp [walk_sum]

end LinearQFT.Expanders
