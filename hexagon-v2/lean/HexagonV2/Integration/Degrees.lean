import HexagonV2.Integration.Average
import HexagonV2.Marks.Probability

/-!
# The mean over the sampled multiplicities

For fixed multiplicities the power of two in the trial weight cancels
the label and filler normalizations. Partitioning the sampler's coins
by its output then cancels the last power of two from the sampler mask.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT
open HexagonV2.Physical HexagonV2.Atoms HexagonV2.Factorial
open HexagonV2.Expansion HexagonV2.Transport HexagonV2.Arrange
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)
open scoped Classical

variable {p q t g m D u a c n h k r e : ℕ}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000

variable (T : HexagonV2.Degrees.Sampler m p a)
  (R : Replicator m n p k c)

theorem fixed_average (α β : Correction.Data q g) (z : Fin m → ℂ)
    (hz : ∀ i, ∑ a : Label p, Atoms.term t D α β i a = Grouped.scale p * z i)
    (x J : Counts m p) (hr : Requested (need h (x,J)) (path R h (x,J)))
    (hs : Sized (2^h) x J (need h (x,J))) :
    avg (weightedTrial T R h t D α β (x,J)) / 2^price (T.mask (x,J)) =
      7 * Expansion.part z x J := by
  unfold weightedTrial
  rw [avg_mul, contribution_avg (by positivity) hr hs _ z hz]
  simp only [baseCost,pow_add]
  field_simp

theorem sampler_partition (v : Transport.Degrees m p → ℂ) :
    avg (fun b => if (T.run b).2.1 then v (T.run b).1 else 0) =
      ∑ y : Transport.Degrees m p,
        if active y.1 y.2 then v y / 2^price (T.mask y) else 0 :=
  Marks.partition (fun b => (T.run b).1) (fun b => (T.run b).2.1)
    (fun y => active y.1 y.2) T.mask T.expected T.valid
    (fun b => v (T.run b).1) v (fun _ _ => rfl)

theorem sampler_average (hr : ∀ x J : Counts m p, active x J →
      Requested (need h (x,J)) (path R h (x,J)) ∧ Sized (2^h) x J (need h (x,J)))
    (α β : Correction.Data q g) (z : Fin m → ℂ)
    (hz : ∀ i, ∑ a : Label p, Atoms.term t D α β i a = Grouped.scale p * z i) :
    avg (fun b => if (T.run b).2.1 then
      avg (weightedTrial T R h t D α β (T.run b).1) else 0) =
        7 * ∑ x : Counts m p, contribution z x := by
  rw [sampler_partition T (fun y => avg (weightedTrial T R h t D α β y)),
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← Expansion.grouped,mul_sum]
  refine sum_congr rfl fun J _ => ?_
  by_cases ha : active x J
  · rw [if_pos ha,if_pos ha]
    exact fixed_average T R α β z hz x J (hr x J ha).1 (hr x J ha).2
  · rw [if_neg ha,if_neg ha,mul_zero]

end HexagonV2.Ports
