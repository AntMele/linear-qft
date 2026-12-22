import HexagonV2.Gates.Minimum
import HexagonV2.Depth.Continuous

/-!
# Lower bounds for every competing circuit

The auxiliary width is arbitrary. The gate and depth tests use the
channel obtained by discarding the auxiliary qubits. The stronger gate
bound uses the joint operator norm. A separate pair of bounds allows
arbitrary one- and two-qubit unitaries and counts only two-qubit gates.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

/-- For gates and depth we charge the very same list, under any valid
schedule. The last field allows even a continuous alphabet. -/
structure LowerBounds (e : Pos A ≃ Fin w) (V : Sq A) (n : ℕ) (ε : ℝ) : Prop where
  gates : ∀ (a : ℕ) (l : List (Gate (w+a))),
    Process.diamond (output l e) (Process.single V) ≤ ε →
    n ≤ l.length ∧ n + precision ε ≤ l.length + 5
  depth : ∀ (a : ℕ) (l : List (Gate (w+a))) (d : ℕ), Scheduled l d →
    Process.diamond (output l e) (Process.single V) ≤ ε →
    0 < d ∧ n/2 ≤ 12 * 2^d ∧ precision ε ≤ 2^d + 4 ∧
      Nat.clog 2 (n + precision ε) ≤ d + 5
  joint : ∀ (a : ℕ) (l : List (Gate (w+a))),
    ‖run l * loadWith e a - loadWith e a * V‖ ≤ ε/2 →
    n ≤ l.length ∧ (n:ℝ) + 2 * Real.logb 2 (1/ε) - 4 ≤ l.length
  arbitrary : ∀ (a : ℕ) (layers : List (List (AnyGate (w+a)))),
    (∀ layer ∈ layers, layer.Pairwise (fun i j => Disjoint i.wires j.wires)) →
    Process.diamond (dataChannel e ((AnyGate.model _).eval layers.flatten))
      (Process.single V) ≤ ε →
    n/2 ≤ 12 * 2^layers.length ∧
      n/2 ≤ 12 + (layers.flatten.map (fun v => v.wires.card-1)).sum

theorem Scheduled.positive {l : List (Gate w)} (hs : Scheduled l d)
    (hl : 0 < l.length) : 0 < d := by
  obtain ⟨layers,rfl,_,hd⟩ := hs
  cases layers with
  | nil => simp at hl
  | cons _ _ => exact (List.length_pos_of_ne_nil (by simp)).trans_le hd

theorem lower_bounds_of_tests (e : Pos A ≃ Fin w) (T : Target n V)
    (P : Precision.Tests n V) (hn : 4 ≤ n) (hp : 0 < ε) (he : ε < 1) :
    LowerBounds e V n ε := by
  constructor
  · intro a l hd
    obtain ⟨hl,ha⟩ := list_lower e l P hp he hd
    have hu : Real.logb 2 (1/ε) ≤ ↑(l.length+5-n) := by
      rw [Nat.cast_sub (by omega : n ≤ l.length+5)]
      push_cast
      linarith
    have hm : precision ε ≤ l.length+5-n := Nat.ceil_le.mpr hu
    exact ⟨hl,by omega⟩
  · intro a l d hs hd
    have hl := (list_lower e l P hp he hd).1
    exact ⟨hs.positive (by omega),depth_data T hs he hd,depth_precision P hp hs hd,
      depth_lower T P hp he hs hd⟩
  · exact fun _ l => list_joint_lower e l P hp he
  · exact fun _ layers hl => continuous_lower e layers hl T he

/-- Neither lower bound depends on the existence of an upper construction. -/
theorem both_lower_bounds (hn : 4 ≤ n) (hp : 0 < ε) (he : ε < 1) :
    LowerBounds (plainWires n) (qft n) n ε ∧
    LowerBounds (controlledWires n) (ctrl (qft n)) n ε :=
  ⟨lower_bounds_of_tests _ (Target.plain n) (Precision.ordinary hn) hn hp he,
    lower_bounds_of_tests _ (Target.controlled n) (Precision.controlled hn) hn hp he⟩

end HexagonV2
