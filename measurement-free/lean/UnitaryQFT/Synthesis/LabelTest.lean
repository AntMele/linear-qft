import UnitaryQFT.Synthesis.LabelWords
import UnitaryQFT.Encoding.Batch

/-! The squared amplitudes on successful labels determine the entire
overlap matrix, since the columns of the original transform are orthogonal. -/
noncomputable section
namespace UnitaryQFT.Twirl
open LinearQFT LinearQFT.Circuit Matrix Finset

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def staged (F : Sq A) (v : A → Ket B) (a : A → A) : Op A ((A × B) × A) :=
  Matrix.of fun z t => if z.2 = a t then F z.1.1 t * v t z.1.2 else 0

def hit (v : A → Ket B) (f : B → A) (t : A) : ℝ :=
  ∑ b : B, if f b = t then ‖v t b‖^2 else 0

omit [Fintype A] [DecidableEq A] in
private theorem erased (t x : A) : xorSubset univ t x = zeros A ↔ x = t := by
  constructor
  · intro h
    apply bit_ext
    intro i
    have hi := congrArg (fun z => atBit z i) h
    simp at hi
    exact hi.symm
  · rintro rfl
    exact xorSubset_again _

theorem staged_test {F : Sq A} (hF : IsIso F) (v : A → Ket B) (f : B → A) :
    (staged F v (fun _ => zeros A))ᴴ *
      (move (Encoding.write (fun z : A × B => f z.2)) * staged F v id) =
      Matrix.diagonal (fun t => (hit v f t : ℂ)) := by
  ext s t
  rw [← Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [move_col,conjTranspose_apply,staged,of_apply,id_eq,
    mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have entry (b : B) :
      ∑ i : A, star (if xorSubset univ t (f b) = zeros A then F i s * v s b else 0) *
        (F i t * v t b) =
      if f b = t then (1 : Sq A) s t * (star (v s b) * v t b) else 0 := by
    rw [← hF.gram,Matrix.mul_apply]
    by_cases h : f b = t
    · simp only [erased,h,if_true,Finset.sum_mul,conjTranspose_apply,StarMul.star_mul]
      apply sum_congr rfl
      intro i _
      ring
    · simp [erased,h]
  simp only [Encoding.write,Encoding.useOn,entry,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases h : s = t
  · subst s
    simp only [if_true,hit,Complex.ofReal_sum]
    apply sum_congr rfl
    intro b _
    by_cases hb : f b = t
    · simp only [hb,if_true,one_mul,Complex.ofReal_pow]
      rw [mul_comm]
      exact Complex.mul_conj' _
    · simp [hb]
  · simp [h]

end UnitaryQFT.Twirl
