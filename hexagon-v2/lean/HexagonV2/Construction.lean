import HexagonV2.Combinations.Correction
import HexagonV2.Switch.List

/-!
# The two unitary circuits

The first two lists use the parallel construction. The alternative
uses the same transformation on short registers and reuses its
workspace from block to block. All four lists include the ordinary
and controlled cases with the joint and diamond norm guarantees.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Listing HexagonV2.Physical HexagonV2.Frame

/-- One parallel realization has all three resource bounds simultaneously.
The final conjunct also gives the bounds with reusable workspace. -/
theorem constructions :
    ∃ (c b : ℕ) (f : ∀ P, Listing.Source P), ShortGenerator f 1 (2*b) ∧
      ∀ n m : ℕ, ∀ hn : 0 < n, ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
        Switch.Printed c n m (plainWires n) (qft n) ε ∧
        Switch.Printed c n m (controlledWires n) (ctrl (qft n)) ε ∧
        Serial (Listing.build f 1 n m hn) m (Listing.budget 1 (2*b)) ε :=
  Switch.both Ports.restores

end HexagonV2
