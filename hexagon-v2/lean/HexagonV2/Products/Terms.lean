import HexagonV2.Ports.Ledger
import HexagonV2.Ports.Banks

/-!
# The flags and bit tests in a physical record

The flags reject malformed labels, apply a signed quarter turn to
each primary slot and leave the other slots unchanged. The three
lookup results impose the input, scalar and output tests separately.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT
open HexagonV2.Physical HexagonV2.Atoms HexagonV2.Factorial
open HexagonV2.Expansion HexagonV2.Transport HexagonV2.Arrange
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D u a b c n H h : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def result (S : Side) (α : Correction.Data q g) (z : Records n H p) : Prop :=
  ∀ i j, (fields z i j).1.1 = true → reads S α (z.2 i j) = true

def clean (t D : ℕ) (α β : Correction.Data q g) (z : Records n H p) : Prop :=
  regular q t g D z ∧ result .low α z ∧ result .digit α z ∧ result .high β z

def dots (q t g D : ℕ) (z : Records n H p) : ℂ :=
  ∏ i, ∏ j, flagValue (flag q t g D (fields z i j))

theorem dots_zero {z : Records n H p} (hz : ¬regular q t g D z) :
    dots q t g D z = 0 := by
  unfold regular at hz
  push_neg at hz
  obtain ⟨i,j,h⟩ := hz
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  simp [flagValue,flag,h]

theorem dots_norm (q t g D : ℕ) (z : Records n H p) : ‖dots q t g D z‖ ≤ 1 := by
  have hh (f : Bool × Bool × Bool) : ‖flagValue f‖ ≤ 1 := by
    rcases f with ⟨x,y,w⟩
    cases x <;> cases y <;> cases w <;> simp [flagValue]
  unfold dots
  simp_rw [norm_prod]
  exact prod_le_one (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _)
    (fun _ _ => prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hh _))

end HexagonV2.Ports
