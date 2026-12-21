import UnitaryQFT.Synthesis.Direct
import UnitaryQFT.Synthesis.ArrayError

/-!
Parallel copies use separate block ancillas and share clean scratch.
The zero block on the whole array is the product of the individual
zero blocks, including the empty product for an array of length zero.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit Twirl
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {g : ℕ} {d : ℝ} {X : Sq A}

theorem Compiles.copies (h : Compiles X g) (r : ℕ) :
    Compiles (Twirl.copies r X) (r*g) := by
  by_cases hr : r = 0
  · subst r
    have he : Twirl.copies 0 X = 1 := by
      ext x y
      rw [Subsingleton.elim x y,one_apply_eq]
      simp [Twirl.copies,parallel]
    rw [he,Nat.zero_mul]
    exact Compiles.of_gate Gates.skip
  obtain ⟨w,hw,U,hU,rfl⟩ := h
  have hc := (Gates.array (fun _ : Fin r => U) (fun _ => hU)).view
    (separate_wire r A (Word w)).symm
  apply Compiles.of_aux hc (by simpa using Nat.mul_le_mul_left r hw)
    le_rfl (Nat.le_mul_of_pos_left g (Nat.pos_of_ne_zero hr))
  intro x y
  simp only [Twirl.copies,parallel,submatrix_apply,of_apply,separate,Equiv.coe_fn_symm_mk,
    zeros_array,zeros_word,read_block]

theorem ApproxBlock.copies (h : ApproxBlock X g d) (hi : IsIso X) (r : ℕ) :
    ApproxBlock (Twirl.copies r X) (r*g) (r*d) := by
  obtain ⟨U,hu,he⟩ := h
  exact ⟨_,hu.copies r,(Twirl.copies_error hu.contract (iso_op_le hi) r).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))⟩

end UnitaryQFT
