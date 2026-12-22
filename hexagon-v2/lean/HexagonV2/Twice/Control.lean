import HexagonV2.Twice.Clean

/-!
# Selecting a unitary without changing the controls

The controls remain in the data register. In particular, if the
auxiliary qubits start and end at b, the data block is diagonal.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

def select (U : A → Sq B) : Sq (A × B) :=
  reorder (Equiv.prodComm _ _) (multiplex U)

theorem select_iso {U : A → Sq B} (h : ∀ a, IsIso (U a)) :
    IsIso (select U) := reorder_iso _ (multiplex_iso h)

theorem select_entry (U : A → Sq B) (x y : A) (b c : B) :
    select U (y,c) (x,b) = if y = x then U x c b else 0 := by
  rw [select,reorder_entry]; rfl

theorem select_block (U : A → Sq B) (b : B) :
    zeroBlock (init A b) (select U) = diagonal (fun x => U x b b) := by
  ext i j
  rw [Taylor.init_entry,select_entry]
  by_cases h : i=j <;> simp [h,diagonal]

theorem select_after (U : A → Sq B) (H : Sq A) (x y : A) (b c : B) :
    (select U * onLeft H B) (y,c) (x,b) = H y x * U y c b := by
  simp [Matrix.mul_apply,select_entry,Fintype.sum_prod_type,onLeft_apply,
    mul_ite,mul_comm]

theorem select_norm {U : A → Sq B} (b : B) {v : A → ℂ}
    (hη : 0 ≤ η) (h : ∀ x, ‖U x b b - v x‖ ≤ η) :
    ‖zeroBlock (init A b) (select U) - diagonal v‖ ≤ η := by
  rw [select_block]
  exact (operator_error_iff _ _ hη).mp (diagonal_near hη h)

end HexagonV2.Twice
