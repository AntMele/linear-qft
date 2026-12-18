import LinearQFT.Expanders.Moves
import LinearQFT.Resource.Weyl

/-! Diagonalize the translations using the already verified Fourier matrix. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

variable {p : ℕ}

def dft (f : Ket (Point p)) : Ket (Point p) :=
  onLeft (qft p) (Word p) *ᵥ (onRight (Word p) (qft p) *ᵥ f)

theorem parseval (f : Ket (Point p)) :
    ∑ w, ‖dft f w‖^2 = ∑ x, ‖f x‖^2 := by
  rw [← len_sq,← len_sq,dft,(qft_iso p).onLeft _,(qft_iso p).onRight _]

theorem dft_apply (f : Ket (Point p)) (w : Point p) :
    dft f w = sc p ^ 2 * ∑ x, wave x w * f x := by
  rcases w with ⟨u,v⟩
  rw [dft,onLeft_mulVec,Fintype.sum_prod_type,mul_sum]
  change ∑ x, qft p u x * (onRight (Word p) (qft p) *ᵥ f) (x,v) = _
  apply sum_congr rfl
  intro x _
  rw [onRight_mulVec]
  simp only [mulVec,dotProduct,wave,χ_add,qft_apply,mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem dft_zero (f : Ket (Point p)) (hf : ∑ x, f x = 0) : dft f 0 = 0 := by
  simp [dft_apply,wave,hf]

theorem change_vars (f : Ket (Point p)) (w : Point p) (a : Move) :
    offset w a * dft (f ∘ step p a) (dual p a w) = dft f w := by
  rw [dft_apply,dft_apply,mul_left_comm,Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (step p a) _ _ fun x => ?_
  rw [wave_step,Function.comp_apply,mul_assoc]

theorem shift_energy (f : Ket (Point p)) (a : Move) :
    ∑ w, diff (dft f) w a = ∑ x, ‖f (step p a x)-f x‖^2 := by
  let g := f ∘ step p a - f
  refine Eq.trans ?_ (parseval g)
  refine Fintype.sum_equiv (dual p a) _ _ fun w => ?_
  have hd : dft g (dual p a w) =
      dft (f ∘ step p a) (dual p a w) - dft f (dual p a w) := by
    simp [g,dft,mulVec_sub]
  rw [hd,diff,← change_vars f w a, ← mul_sub,norm_mul,offset_norm,one_mul]

end LinearQFT.Expanders
