import HexagonV2.Factorial.VerifyCost
import HexagonV2.Lookup.Sort

/-!
# The physical factorial checker

The costs of the local samples and the verified header sort add. The
sort only fixes bits for the rows of groups whose longer list occupies
more than one copy.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Transport HexagonV2.Physical HexagonV2.Marks
open HexagonV2.Arithmetic HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort
variable {H h c b a r s t w k : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

theorem checker_of_sorting (hs : Sorting 10 b) : ∃ c : ℕ, Checking c := by
  obtain ⟨a,ha⟩ := verify_cost b
  refine ⟨sortCharge b+a, ?_⟩
  intro p k h hk hh
  have hH : 0 < 2^h := by positivity
  obtain ⟨S⟩ := sorter_exists hs hk
  refine ⟨⟨S.Coins, routeMask S hH, routeBits S hH, verify S hH, ?_, ?_, ?_, ?_,
    verify_correct S hH⟩⟩
  · exact (sort_width S).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · have hc := (ha hk hh S hH).mono (Nat.le_add_left a (sortCharge b))
    simpa only [gates, mul_assoc] using hc.comp
  · intro g j J d addr hc hsize
    exact (sort_price S hH hc hsize).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · intro g j J d addr z coins hg hc hsize
    exact verify_valid S hH hg hc hsize z coins

theorem checker : ∃ c : ℕ, Checking c := by
  obtain ⟨b,hb⟩ := sorting 10
  exact checker_of_sorting hb

end HexagonV2.Factorial
