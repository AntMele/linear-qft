import HexagonV2.Simultaneous.Minimum
import HexagonV2.Simultaneous.Lists

/-!
# Simultaneously optimal gate count and depth

The same numbered list witnesses the two upper bounds and both errors.
Each minimum ranges independently over all possible lists, schedules
and auxiliary widths. Its lower bound assumes only a data-channel
guarantee.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

/-- The selected list, its error bounds, both attained minima and the
bounds for every competing circuit. -/
structure SimultaneousBounds (v : Numbered w) (e : Pos A ≃ Fin w) (V : Sq A)
    (n C : ℕ) (ε : ℝ) : Prop where
  circuit : ParallelBounds v e V n (precision ε) C
  meets : Meets v.gates e V ε
  schedule : v.layers.length ≤ C * Nat.clog 2 (n + precision ε)
  gates : Optimal e V n C ε
  depth : OptimalDepth e V n C ε
  lower : LowerBounds e V n ε

variable {v : Numbered w}

theorem simultaneous_of_list (T : Target n V) (P : Precision.Tests n V)
    (hn : 4 ≤ n) (hp : 0 < ε) (he : ε < 1)
    (hv : ParallelBounds v e V n (precision ε) C) :
    SimultaneousBounds v e V n C ε := by
  have hm := hv.accuracy ε (precision_spec hp)
  have ht := hv.sharp (by omega)
  have hl := lower_bounds_of_tests e T P hn hp he
  have hs : Scheduled v.gates (C * Nat.clog 2 (n + precision ε)) :=
    ⟨v.layers,v.order,v.legal,ht⟩
  exact ⟨hv,hm,ht,optimal_of_list P hn hp he hv.gates hm.diamond,
    optimal_depth_of_list hl hs hm.diamond,hl⟩

/-- Additive lower bounds on the minima and upper bounds on the actual
printed list and its own disjoint layers. -/
theorem SimultaneousBounds.estimates (h : SimultaneousBounds v e V n C ε) :
    (n + precision ε ≤ minimum e V ε + 5 ∧
     minimum e V ε ≤ v.gates.length ∧ v.gates.length ≤ C * (n + precision ε)) ∧
    (Nat.clog 2 (n + precision ε) ≤ minimumDepth e V ε + 5 ∧
     minimumDepth e V ε ≤ v.layers.length ∧
     v.layers.length ≤ C * Nat.clog 2 (n + precision ε)) ∧
    w + v.auxiliary ≤ C * (n + precision ε) := by
  obtain ⟨a,l,hg,hd⟩ := h.gates.attained
  have hl := (h.lower.gates a l hd).2
  rw [hg] at hl
  exact ⟨⟨hl,minimum_le_list h.meets.diamond,h.circuit.gates⟩,
    ⟨h.depth.additive,minimumDepth_le v.scheduled h.meets.diamond,h.schedule⟩,
    h.circuit.wires⟩

/-- One list is within fixed factors of *any* competitor on both
resources, even if the competitor discards arbitrary auxiliary states. -/
theorem SimultaneousBounds.compare (h : SimultaneousBounds v e V n C ε)
    {l : List (Gate (w+a))} (hs : Scheduled l d)
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    v.gates.length ≤ 3*C*l.length ∧ v.layers.length ≤ 6*C*d := by
  have hg := h.gates.lower.trans (Nat.mul_le_mul_left 3 (minimum_le_list hd))
  have ht := h.depth.lower.trans (Nat.mul_le_mul_left 6 (minimumDepth_le hs hd))
  constructor
  · rw [mul_comm 3 C,mul_assoc]
    exact h.circuit.gates.trans (Nat.mul_le_mul_left C hg)
  · rw [mul_comm 6 C,mul_assoc]
    exact h.schedule.trans (Nat.mul_le_mul_left C ht)

/-- A single family indexed by integer width and precision works at every
positive width. For n ≥ 4 it also attains both asymptotic optima, with
no restriction on the workspace allowed to competing lists. -/
theorem simultaneous (h : Frame.Restores) :
    ∃ (C : ℕ) (f : ParallelLists), 0 < C ∧ AllWidths C f ∧
      ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
        SimultaneousBounds (f n (precision ε)).1 (plainWires n) (qft n) n C ε ∧
        SimultaneousBounds (f n (precision ε)).2
          (controlledWires n) (ctrl (qft n)) n C ε := by
  obtain ⟨C,f,hC,hf⟩ := parallel_lists h
  refine ⟨C,f,hC,hf,?_⟩
  intro n hn ε hp he
  obtain ⟨hv,hu⟩ := hf n (precision ε) (by omega)
  exact ⟨simultaneous_of_list (Target.plain n) (Precision.ordinary hn) hn hp he hv,
    simultaneous_of_list (Target.controlled n) (Precision.controlled hn) hn hp he hu⟩

end HexagonV2
