import UnitaryQFT.Synthesis.LabelTest
import UnitaryQFT.Synthesis.LabelGram

/-! Running the estimator on the second register preserves the Fourier
state of the label. This lets us pass from success probabilities on
basis inputs to one bound on all superpositions. -/
noncomputable section
namespace UnitaryQFT.Twirl
open LinearQFT LinearQFT.Circuit Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]

def enter (A B : Type) [DecidableEq A] [Reg B] [DecidableEq B] :
    Op (A × A) ((A × B) × A) :=
  move fun z => ((z.2,zeros B),z.1)

def leave (A B : Type) [DecidableEq A] [Reg B] [DecidableEq B] :
    Op (A × A) ((A × B) × A) :=
  move fun z => ((z.1,zeros B),z.2)

omit [Reg A] in
theorem enter_iso : IsIso (enter A B) := by
  apply isIso_gram
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [enter,move_col]
  simp [conjTranspose_apply,move,Matrix.one_apply,eq_comm,and_comm]

omit [Reg A] in
theorem leave_iso : IsIso (leave A B) := by
  apply isIso_gram
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [leave,move_col]
  simp [conjTranspose_apply,move,Matrix.one_apply,eq_comm]

def Keeps (F : Sq A) (U : Sq (A × B)) (v : A → Ket B) :=
  ∀ x b t, ∑ y, U (x,b) (y,zeros B) * F y t = F x t * v t b

variable {F : Sq A} {U : Sq (A × B)} {v : A → Ket B} {q r : ℕ}

theorem output_state (h : Keeps F U v) :
    onLeft U A * leave A B * (init A (zeros A) * F) =
      staged F v (fun _ => zeros A) := by
  have he : init A (zeros A) = move (fun z : A => (z,zeros A)) := zero_move
  rw [he, ← Matrix.mul_assoc]
  ext ⟨⟨x,b⟩,j⟩ t
  rw [Matrix.mul_apply,staged,of_apply]
  simp only [leave,move_col,onLeft_apply]
  by_cases hj : j = zeros A <;> simp [hj,h x b t]

theorem input_state {W : Sq ((Fin r → Word q) × B)} {z : (Fin r → Word q) → Ket B}
    (h : Keeps (copies r (qft q)) W z) :
    onLeft W (Fin r → Word q) * enter (Fin r → Word q) B * labeled q r =
      staged (copies r (qft q)) z id := by
  ext ⟨⟨x,b⟩,j⟩ t
  rw [Matrix.mul_apply,Fintype.sum_prod_type,staged,of_apply,sum_comm]
  simp only [enter,move_col,onLeft_apply,labeled,of_apply,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,if_true,id_eq]
  by_cases hj : j = t <;> simp [hj,h x b t]

end UnitaryQFT.Twirl
