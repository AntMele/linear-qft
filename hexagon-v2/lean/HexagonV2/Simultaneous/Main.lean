import HexagonV2.Main

/-!
# Optimal gate count and depth for the ordinary and controlled QFT

The integer inputs n and m select one pair of numbered lists. For
n ≥ 1 and m ≥ 0 they have joint error at most 2⁻ᵐ/2 and diamond
error at most 2⁻ᵐ. Each uses at most C(n+m) wires and gates. Its
schedule has at most C max(1, ⌈log₂(n+m)⌉) disjoint layers.

For n ≥ 4, both minima are attained over arbitrary auxiliary widths.
The same pair of lists achieves the matching upper bounds. The
formulation with real logarithms follows by rounding the precision
and bounding the effect of this rounding. These are circuit resource
bounds. The binary length estimate in `ParallelBounds.bits` concerns
the output, without a running-time assertion.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

/-- The gate count and depth parts of the main theorem. The same family
covers every width, every dyadic precision and every real 0 < ε < 1.
For the case m = n see `DyadicBounds.exponential`. -/
theorem gate_count_and_depth :
    ∃ (C : ℕ) (f : ParallelLists), 0 < C ∧ AllWidths C f ∧
      (∀ n m : ℕ, 4 ≤ n → 0 < m →
        DyadicBounds (f n m).1 (plainWires n) (qft n) n m C ∧
        DyadicBounds (f n m).2 (controlledWires n) (ctrl (qft n)) n m C) ∧
      ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
        SimultaneousBounds (f n (precision ε)).1 (plainWires n) (qft n) n C ε ∧
        SimultaneousBounds (f n (precision ε)).2
          (controlledWires n) (ctrl (qft n)) n C ε := by
  obtain ⟨C,f,hC,hf,ho⟩ := optimal_qft
  refine ⟨C,f,hC,hf,?_,ho⟩
  intro n m hn hm
  have he : 1/(2:ℝ)^m < 1 := by
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact one_lt_pow₀ (by norm_num) hm.ne'
  obtain ⟨hu,hv⟩ := ho n hn _ (by positivity) he
  rw [dyadic_precision] at hu hv
  exact ⟨hu.dyadic,hv.dyadic⟩

private theorem log_minima {v : Numbered w} (h : SimultaneousBounds v e V n C ε)
    (hn : 4 ≤ n) (hp : 0 < ε) (he : ε < 1) :
    let x := (n:ℝ) + Real.logb 2 (1/ε)
    let G := (minimum e V ε:ℝ)
    let D := (minimumDepth e V ε:ℝ)
    (x ≤ 3*G ∧ G ≤ 2*C*x) ∧ (Real.logb 2 x ≤ 6*D ∧ D ≤ 2*C*Real.logb 2 x) := by
  obtain ⟨⟨hg,hg',hg''⟩,⟨hd,hd',hd''⟩,_⟩ := h.real hn hp he
  exact ⟨⟨hg,(Nat.cast_le.mpr hg').trans hg''⟩,
    ⟨hd,(Nat.cast_le.mpr hd').trans hd''⟩⟩

/-- Explicit inequalities with real logarithms for the gate and depth
minima of both targets. The minimum costs depend only on the data
channel after discarding all auxiliary qubits. -/
theorem real_minima :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      let x := (n:ℝ) + Real.logb 2 (1/ε)
      let G := (minimum (plainWires n) (qft n) ε:ℝ)
      let D := (minimumDepth (plainWires n) (qft n) ε:ℝ)
      let Gc := (minimum (controlledWires n) (ctrl (qft n)) ε:ℝ)
      let Dc := (minimumDepth (controlledWires n) (ctrl (qft n)) ε:ℝ)
      ((x ≤ 3*G ∧ G ≤ 2*C*x) ∧ (Real.logb 2 x ≤ 6*D ∧ D ≤ 2*C*Real.logb 2 x)) ∧
      ((x ≤ 3*Gc ∧ Gc ≤ 2*C*x) ∧ (Real.logb 2 x ≤ 6*Dc ∧ Dc ≤ 2*C*Real.logb 2 x)) := by
  obtain ⟨C,_,hC,_,ho⟩ := optimal_qft
  refine ⟨C,hC,?_⟩
  intro n hn ε hp he
  obtain ⟨hu,hv⟩ := ho n hn ε hp he
  exact ⟨log_minima hu hn hp he,log_minima hv hn hp he⟩

end HexagonV2
