import UnitaryQFT.Quantum.Control
import UnitaryQFT.Reduction

/-! Appendix A. All controls are exact, including the relative phase.
One clean temporary bit suffices for controlling a dyadic phase. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit
open scoped Real Matrix.Norms.L2Operator

theorem ctrl_phase {p : ℕ} (t : Word p) :
    ctrl (rotation t) = diagonal (fun z : Bool × Bool => both t z.1 z.2) := by
  ext ⟨c,i⟩ ⟨r,j⟩
  cases c <;> cases r <;> simp [ctrl, branches_apply, rotation, both,
    diagonal_apply, Matrix.one_apply]

theorem ctrl_rotation {p : ℕ} (t : Word p) (hp : p ≤ 3) : Gates 3 (ctrl (rotation t)) 40 1 := by
  have hc := (((Phase.single t hp).right (Bool × Bool)).through (toffoli (by decide))).gate
  rw [ctrl_phase]
  apply Gates.clean hc
  ext ⟨⟨c,i⟩,a⟩ ⟨r,j⟩
  cases a <;> simp [zeroIn, appendKet, diagonal_mul, mul_diagonal, ccx, both]
  split_ifs <;> simp_all

theorem ctrl_cnot : Gates 3 (ctrl (perm cx)) 19 0 := by
  apply ((toffoli (by decide : 3 ≤ 3)).gate.view (Wiring.assoc Bool Bool Bool).symm).congr
  ext ⟨c,i,a⟩ ⟨r,j,b⟩
  cases c <;> cases r <;> simp [ctrl, branches_apply, move, ccx, perm, cx, Matrix.one_apply]

private theorem quarter_phase : χ (1 : Word 2) = Complex.I := by
  have h := χ_nat 2 1
  norm_num [turn] at h
  rw [h,show 2 * π * (1/(4:ℝ)) = π/2 by ring, LinearQFT.phase,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

private theorem eighth_phase : χ (1 : Word 3) = sc 1 + sc 1 * Complex.I := by
  have h := χ_nat 3 1
  norm_num [turn] at h
  have he : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [h,show 2 * π * (1/(8:ℝ)) = π/4 by ring, LinearQFT.phase,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four, he]
  simp [sc]

private def changeBasis : Sq Bool :=
  rotation (1 : Word 2) * (hadamard * (rotation (1 : Word 3) * hadamard))

private theorem change_cost : Gates 3 changeBasis 4 0 :=
  .mul (.phase _ (by decide)) (.mul .H (.mul (.phase _ le_rfl) .H))

/-- The basis change sends Z to H. Comparing the two products avoids
any choice of a global phase for the basis change. -/
private theorem intertwine :
    changeBasis * rotation (1 : Word 1) = hadamard * changeBasis := by
  have hs : sc 1 ^ 2 = 1/2 := by norm_num [sc_sq]
  ext i j
  cases i <;> cases j <;>
    simp [changeBasis, rotation, Matrix.mul_apply, diagonal_apply, LinearQFT.hadamard, minus_one,
      quarter_phase, eighth_phase] <;> ring_nf <;>
    norm_num [Complex.I_sq, hs, show sc 1 ^ 3 = sc 1 / 2 by rw [pow_succ, hs]; ring,
      show sc 1 ^ 4 = 1 / 4 by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, hs]; norm_num] <;> ring

theorem ctrl_H : Gates 3 (ctrl hadamard) 13 0 := by
  have hz : Gates 3 (ctrl (rotation (1 : Word 1))) 5 0 := by
    rw [ctrl_phase]
    exact (controlled _ (by decide)).gate
  have hh : onRight Bool changeBasis * ctrl (rotation (1 : Word 1)) =
      ctrl hadamard * onRight Bool changeBasis := by
    ext ⟨c,i⟩ ⟨r,j⟩
    have h := congrArg (fun U : Sq Bool => U i j) intertwine
    simp [Matrix.mul_apply] at h
    cases c <;> cases r <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, onRight_apply,
      ctrl, branches_apply, Matrix.one_apply, mul_ite, ite_mul]
    · cases j <;> simp
    · exact h
  have hc := change_cost.right Bool
  apply ((hc.mul hz).mul hc.adjoint).congr
  rw [hh, Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hc.iso.gram, Matrix.mul_one]


variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]

omit [Reg A] in
theorem ctrl_clean {U : Sq A} {V : Sq (A × B)}
    (h : V * zeroIn A B = zeroIn A B * U) :
    ctrlWork V * zeroIn (Bool × A) B = zeroIn (Bool × A) B * ctrl U := by
  change V * init A (zeros B) = init A (zeros B) * U at h
  change ctrlWork V * init (Bool × A) (zeros B) = init (Bool × A) (zeros B) * ctrl U
  rw [ctrl_input, ctrl_output, h]

theorem ctrl_cost {U : Sq A} {g a : ℕ} (h : Gates 3 U g a) :
    Gates 3 (ctrl U) (40*g) (a+1) := by
  induction h with
  | skip =>
    have he (A : Type) [DecidableEq A] : ctrl (1 : Sq A) = 1 := by
      ext ⟨c,i⟩ ⟨d,j⟩
      cases c <;> cases d <;> simp [ctrl, branches_apply, Matrix.one_apply]
    rw [he]
    exact Gates.skip.mono le_rfl (by decide)
  | H => exact ctrl_H.mono (by decide) (by decide)
  | X => exact Gates.cnot.mono (by decide) (by decide) |>.congr (by
      ext ⟨c,i⟩ ⟨d,j⟩
      cases c <;> cases d <;> simp [ctrl, branches_apply, perm, flipBit, cx, Matrix.one_apply])
  | phase t hp => exact ctrl_rotation t hp
  | cnot => exact ctrl_cnot.mono (by decide) (by decide)
  | mul _ _ ih ih' =>
    rw [ctrl_mul, mul_add]
    exact (ih.mul ih').mono le_rfl (by omega)
  | left _ _ ih =>
    rw [ctrl_left]
    exact (ih.left _).view (Wiring.assoc _ _ _).symm
  | view _ he ih =>
    rw [ctrl_view]
    exact ih.view ((Wiring.refl Bool).prod he)
  | clean _ he ih =>
    exact ((ih.view (Wiring.assoc _ _ _)).clean (ctrl_clean he)).mono (by omega) (by omega)
  | mono _ hg ha ih => exact ih.mono (by omega) (by omega)

def ControlledTarget (n m K G : ℕ) (ε : ℝ) : Prop :=
  ∃ (P w : ℕ) (W : Sq ((Bool × Word n) × (Word P × Word w))),
    P + w ≤ workFactor K G * bits n m ∧
    Gates 3 W (40 * (gateFactor K G * (n+m))) (workFactor K G * bits n m + 1) ∧
    Compiler.Discrete W (9 * (40 * (gateFactor K G * (n+m)))) ∧
    ‖W * init (Bool × Word n) ((0 : Word P),(0 : Word w)) -
      init (Bool × Word n) ((0 : Word P),(0 : Word w)) * ctrl (qft n)‖ ≤ ε/2 ∧
    Process.diamond (reduced W (0,0)) (Process.single (ctrl (qft n))) ≤ ε

theorem control_target {n m K G : ℕ} {ε : ℝ} (h : Target n m K G ε) :
    ControlledTarget n m K G ε := by
  obtain ⟨P,w,W,hw,hW,_,he,_⟩ := h
  have hd := (norm_nonneg _).trans he
  have hj := ctrl_joint hd ((operator_error_iff _ _ hd).mpr he)
  have hc : Gates 3 (ctrlWork W) (40 * (gateFactor K G * (n+m))) (workFactor K G * bits n m + 1) :=
    (ctrl_cost hW).view (Wiring.assoc _ _ _)
  exact ⟨P,w,ctrlWork W,hw,hc,Compiler.of_gates hc,(operator_error_iff _ _ hd).mp hj,
    (joint_diamond hc.iso (ctrl_iso (qft_iso n)) hd hj).trans (by linarith)⟩

theorem controlled_accuracy {n K G : ℕ} {ε : ℝ} (hs : Short K G) (hk : 0 < K)
    (hn : 0 < n) (hε : 0 < ε) : ControlledTarget n (precision ε) K G ε :=
  control_target (arbitrary_accuracy hs hk hn hε)

end UnitaryQFT
