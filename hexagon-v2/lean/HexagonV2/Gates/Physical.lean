import UnitaryQFT.Classical.Discard
import UnitaryQFT.Precision.LowerBound

/-!
# From physical wires to the cost lower bound

A candidate may choose any number of zero-initialized work wires. Its
cost is the length of its actual instruction list. Only the data channel
enters the minimization, even when the construction has a joint guarantee.
-/
noncomputable section
namespace HexagonV2
open Matrix LinearQFT LinearQFT.Circuit LinearQFT.Compiler
open UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w a n : ℕ} (e : Pos A ≃ Fin w) (l : List (Gate (w+a)))

/- The basis change is a permutation of wire names only. -/
omit [Fintype A] [DecidableEq A] in
theorem layout : Wiring (splitWires e a).symm := by
  rintro ⟨j,_⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    refine ⟨Sum.inl (e.symm i),fun x => ?_⟩
    change (splitWires e a).symm x (finSumFinEquiv (.inl i)) = _
    simp only [splitWires,Equiv.symm_apply_apply,Equiv.coe_fn_symm_mk,Sum.elim_inl]
    rfl
  | inr i =>
    refine ⟨Sum.inr i,fun x => ?_⟩
    change (splitWires e a).symm x (finSumFinEquiv (.inr i)) = _
    simp only [splitWires,Equiv.symm_apply_apply,Equiv.coe_fn_symm_mk,Sum.elim_inr]
    rfl

/-- View the physical matrix in data/work coordinates. -/
def physical : Sq (A × Word a) :=
  (run l).submatrix (splitWires e a).symm (splitWires e a).symm

theorem physical_cost : Discrete (physical e l) l.length :=
  ((run_alphabet l).view (layout e)).discrete

theorem physical_load :
    physical e l * init A (0 : Word a) =
      perm (splitWires e a) * (run l * loadWith e a) := by
  rw [← split_load e,← Matrix.mul_assoc,← Matrix.mul_assoc]
  congr 1
  ext i j
  rw [perm_mul,← move_perm,move_col,physical,submatrix_apply,Equiv.symm_apply_apply]

theorem physical_act (X : Sq A) :
    (reduced (physical e l) (0 : Word a)).act X = (output l e).act X := by
  rw [reduced,output,discardWork,Process.seq_act,Process.seq_act,Process.seq_act,
    Process.single_act,Process.single_act,Process.single_act,physical_load,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable {ε : ℝ} {V : Sq A}

theorem physical_diamond (hv : IsIso V)
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    Process.diamond (reduced (physical e l) (0 : Word a)) (Process.single V) ≤ ε := by
  have ht := (Process.TP.single ((physical_cost e l).iso.mul (init_iso (0 : Word a)))).seq
    readRight_tp
  have hu := (Process.TP.single ((run_iso l).mul (loadWith_iso e a))).seq (discard_load e a).tp
  apply (Process.diamond_le ht (Process.TP.single hv) _).mpr
  have h := (Process.DiamondLE.of_eq (physical_act e l)).triangle
    ((Process.diamond_le hu (Process.TP.single hv) _).mp hd)
  simpa only [zero_add] using h

theorem physical_joint (hε : 0 ≤ ε)
    (hj : ‖run l * loadWith e a - loadWith e a * V‖ ≤ ε/2) :
    ‖physical e l * init A (0 : Word a) - init A (0 : Word a) * V‖ ≤ ε/2 := by
  have h := post (perm_iso (splitWires e a))
    ((operator_error_iff _ _ (by positivity : 0 ≤ ε/2)).mpr hj)
  rw [← physical_load,← Matrix.mul_assoc _ (loadWith e a),split_load] at h
  exact (operator_error_iff _ _ (by positivity)).mp h

/-- The lower bound charges only printed gates and allows arbitrary garbage. -/
theorem list_lower (T : Precision.Tests n V) (hp : 0 < ε) (he : ε < 1)
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    n ≤ l.length ∧ (n : ℝ) + Real.logb 2 (1/ε) - 5 ≤ l.length :=
  T.diamond hp he (physical_cost e l) (physical_diamond e l T.iso hd)

/-- The joint error hypothesis gives twice the coefficient on precision. -/
theorem list_joint_lower (T : Precision.Tests n V) (hp : 0 < ε) (he : ε < 1)
    (hj : ‖run l * loadWith e a - loadWith e a * V‖ ≤ ε/2) :
    n ≤ l.length ∧ (n : ℝ) + 2 * Real.logb 2 (1/ε) - 4 ≤ l.length :=
  T.joint hp he (physical_cost e l) (physical_joint e l hp.le hj)

end HexagonV2
