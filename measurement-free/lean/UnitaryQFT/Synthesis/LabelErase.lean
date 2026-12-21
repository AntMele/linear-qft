import UnitaryQFT.Synthesis.LabelStates
import UnitaryQFT.Synthesis.LabelWires
import UnitaryQFT.Synthesis.LabelBounds

/-! Appendix I. Estimate the label, XOR the estimate into the input,
then reverse the computation. The actual and desired outputs have
a diagonal overlap matrix even for a coherent estimator. -/
noncomputable section
namespace UnitaryQFT.Twirl
open LinearQFT LinearQFT.Circuit Finset Matrix Dyadic
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {g q r : ℕ}

omit [Reg A] in
theorem compression (U : Sq (A × B)) (V : Sq ((A × B) × A)) :
    zeroBlock (init (A × A) (zeros B))
      (((onLeft U A)ᴴ * V * onLeft U A).submatrix (stageOut A B) (stageIn A B)) =
    (onLeft U A * leave A B)ᴴ * V * (onLeft U A * enter A B) := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (leave A B)ᴴ,
      Matrix.mul_assoc (leave A B)ᴴ]
  ext i j
  rw [read_block,submatrix_apply,enter,move_col]
  generalize (onLeft U A)ᴴ * V * onLeft U A = T
  simp [leave,conjTranspose_apply,move,stageOut,stageIn,Matrix.mul_apply,
    ite_mul]

omit [Reg A] in
theorem undo {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {W : Op X Y} {S : Op A Y} {T : Op A X}
    (hw : IsIso W) : ‖Wᴴ * S - T‖ ≤ ‖S - W*T‖ := by
  rw [show Wᴴ * S - T = Wᴴ * (S - W*T) by
    rw [Matrix.mul_sub,← Matrix.mul_assoc Wᴴ W,hw.gram,Matrix.one_mul]]
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_left (norm_nonneg _) (iso_op_le hw)

theorem erase_label {U : Sq (Words q r × B)} {f : B → Words q r}
    {v : Words q r → Ket B} (hU : Gates 3 U g g) (hf : Projection f)
    (ht : Keeps (copies r (qft q)) U v)
    (hp : ∀ i, |1 - hit v f i| ≤ 1/204800) :
    Erases q r (2*g+10*(r*q)+5*width B) := by
  let A := Words q r
  let X := onLeft U A * enter A B
  let Y := onLeft U A * leave A B
  let W := move (Encoding.write (fun z : A × B => f z.2))
  have hW : IsIso W :=
    (copy_subset (P:=3) (hf.comp (Projection.snd (A:=A))) univ).gate.iso
  have hx : IsIso X := (hU.iso.onLeft A).mul enter_iso
  have hy : IsIso Y := (hU.iso.onLeft A).mul leave_iso
  have hi := copies_iso r (qft_iso q)
  have hc := stage_cost hU hf
  rw [compression,width_array,Fintype.card_fin,width_word] at hc
  refine ⟨_,hc,?_⟩
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  apply (undo hy).trans
  apply le_of_sq_le_sq _ (by norm_num)
  apply (label_gram (hW.mul (hx.mul (labeled_iso q r))) (hy.mul ((init_iso _).mul hi))).trans
  rw [show X * labeled q r = _ from input_state ht,
      show Y * (init A (zeros A) * copies r (qft q)) = _ from output_state ht]
  unfold W
  rw [staged_test hi v f]
  exact (mul_le_mul_of_nonneg_left (probability_gram _ (by norm_num) hp)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

end UnitaryQFT.Twirl
