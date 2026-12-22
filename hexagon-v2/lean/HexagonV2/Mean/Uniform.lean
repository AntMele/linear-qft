import HexagonV2.Frame.Family
import UnitaryQFT.Sampling.Average

/-!
# Uniform superpositions on arbitrary registers

We apply all the Hadamards in parallel. Each matrix entry in the
first column is the same, so the squared modulus is the reciprocal
of the number of register values.
-/

noncomputable section
namespace HexagonV2.Mean
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Simulation HexagonV2.Correction HexagonV2.Twice
open scoped ComplexConjugate
open UnitaryQFT.Preprocessing.Wired.Sampling


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def uniform (B : Type) [Reg B] : Sq B :=
  (LinearQFT.parallel (fun _ : Pos B => hadamard)).submatrix Reg.enc Reg.enc

theorem uniform_build (B : Type) [Fintype B] [DecidableEq B] [Reg B] :
    Builds (uniform B) (width B*9) 9 :=
  ((atoms (Gates.H (P:=3))).copies (Pos B)).view (bits_layout B)

theorem uniform_iso (B : Type) [Fintype B] [DecidableEq B] [Reg B] :
    IsIso (uniform B) :=
  (LinearQFT.parallel_iso (fun _ : Pos B => hadamard_iso)).coords _ _

omit [Fintype B] [DecidableEq B] in
theorem uniform_entry (x y : B) : uniform B x (zeros B) = uniform B y (zeros B) := by
  simp [uniform,LinearQFT.parallel,zeros,LinearQFT.hadamard]

theorem uniform_weight (x : B) :
    conj (uniform B x (zeros B)) * uniform B x (zeros B) = (Fintype.card B:ℂ)⁻¹ := by
  have hz := congrArg (fun U : Sq B => U (zeros B) (zeros B)) (uniform_iso B).gram
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply,ite_true] at hz
  have hw : (Fintype.card B:ℂ) *
      (conj (uniform B x (zeros B)) * uniform B x (zeros B)) = 1 := by
    calc
      _ = ∑ _ : B, conj (uniform B x (zeros B)) * uniform B x (zeros B) := by simp
      _ = _ := by
        refine Eq.trans (sum_congr rfl ?_) hz
        intro y _
        rw [uniform_entry x y]; rfl
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hw)

theorem left {U : Sq A} (h : Close U g d η)
    (B : Type) [Fintype B] [DecidableEq B] [Reg B] :
    Close (onLeft U B) g d η := by
  obtain ⟨hu,V,hv,he⟩ := h
  have hd := (norm_nonneg _).trans he
  refine ⟨?_,_,hv.left B,(operator_error_iff _ _ hd).mp
    (((operator_error_iff _ _ hd).mpr he).onLeft hd B)⟩
  have hx := ((operator_error_iff U 0 zero_le_one).mpr (by simpa using hu)).onLeft zero_le_one B
  have hz : onLeft (0:Sq A) B = 0 := by
    ext ⟨x,b⟩ ⟨y,c⟩
    simp [onLeft_apply]
  simpa only [hz,sub_zero] using (operator_error_iff _ _ zero_le_one).mp hx

end HexagonV2.Mean
