import HexagonV2.Fields.Rows
import HexagonV2.Fields.Query
import HexagonV2.Fields.Flag
import HexagonV2.Fields.Charge

/-!
# Cost of the slot arithmetic

All constants are independent of the number of records, the number
of slots, and the length of the words.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s r l e j : ℕ}
  {A B : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

theorem field_cost : ∃ c, FieldCost c := by
  obtain ⟨d,hd⟩ := fields_cost
  obtain ⟨a,ha⟩ := query_cost
  obtain ⟨b,hb⟩ := flag_cost
  obtain ⟨e,he⟩ := charge_cost
  refine ⟨d+a+b+e+500,?_⟩
  intro p q t g D u h n hp ht hq hk _ hD _ hu hh
  have hw := Atoms.width_bound hq
  refine ⟨(hd (n:=n) hh).mono (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)),
    fun S => ((ha hp hw hk hD hu S).mono (by omega)).comp,
    ((hb (D:=D) hp (show t ≤ q by omega) hq hk).mono (by omega)).comp,
    ((he hp hw hk).mono (by omega)).comp,((chargeMask_cost p).mono (by omega)).comp⟩

end HexagonV2.Ports
