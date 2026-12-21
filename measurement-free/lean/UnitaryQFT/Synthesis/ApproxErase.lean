import UnitaryQFT.Synthesis.Readout

/-! Approximate erasure. Implementations of the estimator and its
adjoint can use separate scratch registers. The estimate itself need
not be kept on extra wires if it can be computed reversibly. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Twirl Subword Dyadic
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {g c q k : ℕ} {δ : ℝ}

def xorResult (f : B → A) :=
  move (write (fun z : A × B => f z.2))

def erase (U : Sq (A × B)) (f : B → A) :=
  zeroBlock (init (A × A) (zeros B))
    (((onLeft U A)ᴴ * xorResult f * onLeft U A).submatrix (stageOut A B) (stageIn A B))

theorem xor_gates {f : B → A} (hf : Computes f c) :
    Gates 3 (xorResult f) (width A + c) (width A + c) :=
  copy_compute (hf.pre (Projection.snd (A := A)))

theorem erase_cost {U : Sq (A × B)} {f : B → A} (hU : ApproxBlock U g δ)
    (hi : IsIso U) (hf : Computes f c) :
    ApproxBlock (erase U f) (2*g+c+7*width A+4*width B) (2*δ) := by
  have hc := xor_gates hf
  have hp := hU.left A
  have hw := (hp.adjoint.mul (.of_gate hc) (iso_op_le hc.iso)).mul hp (iso_op_le (hi.onLeft A))
  exact ((hw.wire (stageOut_wire A B) (stageIn_wire A B)).hide).mono
    (by simp only [width_prod]; omega) (by linarith)

theorem ideal_error {U : Sq (Words q k × B)} {f : B → Words q k}
    {v : Words q k → Ket B} (hU : IsIso U) (hf : Computes f c)
    (ht : Keeps (copies k (qft q)) U v)
    (hp : ∀ i, |1 - hit v f i| ≤ 1/409600) :
    ‖erase U f * labeled q k - init (Words q k) (zeros (Words q k)) * copies k (qft q)‖
      ≤ 3/1280 := by
  let A := Words q k
  let X := onLeft U A * enter A B
  let Y := onLeft U A * leave A B
  have hx : IsIso X := (hU.onLeft A).mul enter_iso
  have hy : IsIso Y := (hU.onLeft A).mul leave_iso
  have hi := copies_iso k (qft_iso q)
  rw [erase, compression, Matrix.mul_assoc,Matrix.mul_assoc]
  apply (undo hy).trans
  apply le_of_sq_le_sq _ (by norm_num)
  apply (label_gram ((xor_gates hf).iso.mul (hx.mul (labeled_iso q k)))
    (hy.mul ((init_iso _).mul hi))).trans
  rw [show X * labeled q k = _ from input_state ht,
      show Y * (init A (zeros A) * copies k (qft q)) = _ from output_state ht]
  rw [xorResult,staged_test hi v f]
  exact (mul_le_mul_of_nonneg_left (probability_gram _ (by norm_num) hp)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

theorem erase_approx {U : Sq (Words q k × B)} {f : B → Words q k}
    {v : Words q k → Ket B} (hU : ApproxBlock U g (1/2560))
    (hi : IsIso U) (hf : Computes f c) (ht : Keeps (copies k (qft q)) U v)
    (hp : ∀ i, |1 - hit v f i| ≤ 1/409600) :
    Erases q k (2*g+c+7*(k*q)+4*width B) := by
  obtain ⟨V,hV,he⟩ := erase_cost hU hi hf
  rw [width_array,Fintype.card_fin,width_word] at hV
  refine ⟨V,hV,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (erase U f * labeled q k) _).trans
  rw [← Matrix.sub_mul]
  have h := (l2_opNorm_mul (V - erase U f) (labeled q k)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (iso_op_le (labeled_iso q k))).trans he)
  exact (add_le_add h (ideal_error hi hf ht hp)).trans (by norm_num)

end UnitaryQFT.Readout
