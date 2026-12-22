import HexagonV2.Construction
import HexagonV2.Simultaneous.Logarithms
import HexagonV2.Simultaneous.Dyadic

/-!
# Optimal gate count and depth of the QFT

The two minima allow arbitrary workspace. Each output circuit is
one numbered gate list with its own disjoint layers. Both error
guarantees and all three cost bounds hold for that same list.

Theorem `optimal_qft` supplies the two lists for all widths. Theorem
`optimal_resources` states the bounds with real base-two logarithms.
The alternative with reusable workspace is in `constructions`.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing

theorem optimal_qft :
    ∃ (C : ℕ) (f : ParallelLists), 0 < C ∧ AllWidths C f ∧
      ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
        SimultaneousBounds (f n (precision ε)).1 (plainWires n) (qft n) n C ε ∧
        SimultaneousBounds (f n (precision ε)).2
          (controlledWires n) (ctrl (qft n)) n C ε :=
  simultaneous Ports.restores

def Resources {A : Type} [Reg A] [Fintype A] [DecidableEq A] {w : ℕ}
    (v : Numbered w) (e : Pos A ≃ Fin w) (V : Sq A) (C : ℕ) (x ε : ℝ) :=
  Meets v.gates e V ε ∧
    (x ≤ 3*(minimum e V ε:ℝ) ∧ minimum e V ε ≤ v.gates.length ∧
      (v.gates.length:ℝ) ≤ 2*C*x) ∧
    (Real.logb 2 x ≤ 6*(minimumDepth e V ε:ℝ) ∧ minimumDepth e V ε ≤ v.layers.length ∧
      (v.layers.length:ℝ) ≤ 2*C*Real.logb 2 x) ∧
    (↑(w + v.auxiliary):ℝ) ≤ 2*C*x

theorem optimal_resources :
    ∃ (C : ℕ) (f : ParallelLists), 0 < C ∧ AllWidths C f ∧
      ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
        let x := (n:ℝ) + Real.logb 2 (1/ε)
        Resources (f n (precision ε)).1 (plainWires n) (qft n) C x ε ∧
        Resources (f n (precision ε)).2 (controlledWires n) (ctrl (qft n)) C x ε := by
  obtain ⟨C,f,hC,hf,h⟩ := optimal_qft
  refine ⟨C,f,hC,hf,?_⟩
  intro n hn ε hp he x
  obtain ⟨h₁,h₂⟩ := h n hn ε hp he
  exact ⟨⟨h₁.meets,h₁.real hn hp he⟩,⟨h₂.meets,h₂.real hn hp he⟩⟩

/-- At every positive integer precision, both lists satisfy the sharp
integer error thresholds. In particular set m = n for exponential accuracy. -/
theorem dyadic_resources :
    ∃ (C : ℕ) (f : ParallelLists), 0 < C ∧ AllWidths C f ∧
      ∀ n m : ℕ, 4 ≤ n → 0 < m →
        DyadicBounds (f n m).1 (plainWires n) (qft n) n m C ∧
        DyadicBounds (f n m).2 (controlledWires n) (ctrl (qft n)) n m C := by
  obtain ⟨C,f,hC,hf,h⟩ := optimal_qft
  refine ⟨C,f,hC,hf,?_⟩
  intro n m hn hm
  have he : 1/(2:ℝ)^m < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) hm.ne')
  have hh := h n hn _ (by positivity) he
  rw [dyadic_precision] at hh
  exact ⟨hh.1.dyadic,hh.2.dyadic⟩

end HexagonV2
