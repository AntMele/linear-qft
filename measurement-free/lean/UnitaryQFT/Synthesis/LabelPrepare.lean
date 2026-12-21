import UnitaryQFT.Synthesis.Direct

/-! Appendix I. A single layer of product phases prepares the
Fourier states of all input words while retaining their labels. -/
noncomputable section
namespace UnitaryQFT.Twirl
open LinearQFT LinearQFT.Circuit Shifts Matrix Finset

def labeled (q r : ℕ) :
    Op (Fin r → Word q) ((Fin r → Word q) × (Fin r → Word q)) :=
  Matrix.of fun z t => if z.1 = t then copies r (qft q) z.2 t else 0

theorem labeled_eq (q r : ℕ) :
    productLayer q r * onRight (Fin r → Word q) (copies r (wordHadamards q)) *
      init (Fin r → Word q) (zeros (Fin r → Word q)) = labeled q r := by
  have hh (i : Word q) : wordHadamards q i 0 = sc q := by
    have h := wordHadamards_apply q
    rw [mul_basis] at h
    exact congrFun h i
  have he : init (Fin r → Word q) (zeros (Fin r → Word q)) =
      move (fun z : Fin r → Word q => (z,zeros (Fin r → Word q))) := zero_move
  rw [he]
  ext ⟨x,y⟩ t
  rw [move_col,productLayer,diagonal_mul,onRight_apply,labeled,of_apply]
  by_cases h : x = t
  · subst t
    rw [if_pos rfl,if_pos rfl,Batch.ideal_product]
    simp only [copies,parallel,of_apply,zeros_array,zeros_word,hh,qft_apply,prod_mul_distrib]
    exact mul_comm _ _
  · rw [if_neg h,if_neg h,mul_zero]

theorem labeled_iso (q r : ℕ) : IsIso (labeled q r) := by
  rw [← labeled_eq]
  have hp : IsIso (productLayer q r) :=
    diagonal_iso (fun z => norm_χ (z.1 ⬝ᵥ z.2))
  exact (hp.mul ((copies_iso r (wordHadamards_gates q).iso).onRight _)).mul (init_iso _)

end UnitaryQFT.Twirl
