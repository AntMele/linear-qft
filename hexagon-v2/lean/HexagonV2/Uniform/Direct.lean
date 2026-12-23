import HexagonV2.Uniform.Budget
import UnitaryQFT.Listing.Uniform

/-!
# Controlling a short output directly

When the entire ordinary gate list fits in the logarithmic depth
budget, the serial control compiler preserves that order of growth.
This covers the one-qubit example without a second exhaustive search.
-/

namespace HexagonV2.Uniform
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} {n w a m d g k i : ℕ}

open UnitaryQFT.Preprocessing.Listing

variable {c b : ℕ} {ε : ℝ}

theorem Plan.Guarantee.mono [Fintype A] [DecidableEq A] [Reg A]
    {e : Pos A ≃ Fin w} {U : Sq A} {o : Plan w} (ho : o.Guarantee n m c e U ε)
    (hc : c ≤ b) : o.Guarantee n m b e U ε :=
  ⟨ho.work.trans (Nat.mul_le_mul_right _ hc),ho.count.trans (Nat.mul_le_mul_right _ hc),
    ho.depth.trans (Nat.mul_le_mul_right _ hc),ho.legal,ho.accuracy⟩

/-- Serial expansion of a list whose entire length fits in the depth budget. -/
def direct (o : Plan n) : Plan (1+n) :=
  ⟨o.aux+1,(Control.withControl o.gates).map (fun g => [g])⟩

theorem direct_gates (o : Plan n) :
    (direct o).gates = Control.withControl o.gates := by
  change ((Control.withControl o.gates).map (fun g => [g])).flatten = _
  induction Control.withControl o.gates with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,List.flatten_cons,ih,List.singleton_append]

theorem direct_correct {o : Plan n} (ho : Meets o.gates (plainWires n) (qft n) ε)
    (he : 0 ≤ ε) : Meets (direct o).gates (controlledWires n) (ctrl (qft n)) ε := by
  have ha : Acts o.gates (line o.aux) (line o.aux) (qft n) (ε/2) := by
    rw [line_eq]
    exact (operator_error_iff _ _ (by positivity)).mpr ho.joint
  have hc := Control.withControl_spec o.gates (by positivity) ha
  rw [direct_gates]
  exact Acts.meets hc (ctrl_iso (qft_iso _)) he

theorem direct_guarantee {o : Plan n} (ho : o.Guarantee n m c (plainWires n) (qft n) ε)
    (hn : 0 < n) (he : 0 ≤ ε) (hl : o.gates.length ≤ Nat.clog 2 (n+m)+1) :
    (direct o).Guarantee n m (75*c+75) (controlledWires n) (ctrl (qft n)) ε := by
  have hu := Control.withControl_size o.gates
  refine ⟨?_,?_,?_,?_,direct_correct ho.accuracy he⟩
  · have := ho.work
    change o.aux+1 ≤ _
    rw [add_mul,mul_assoc]
    omega
  · rw [direct_gates]
    exact (hu.trans (Nat.mul_le_mul_left _ ho.count)).trans
      (by rw [add_mul,mul_assoc]; omega)
  · change ((Control.withControl o.gates).map (fun g => [g])).length ≤ _
    rw [List.length_map]
    exact (hu.trans (Nat.mul_le_mul_left _ hl)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · intro l h
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
    exact List.pairwise_singleton _ _

end HexagonV2.Uniform
