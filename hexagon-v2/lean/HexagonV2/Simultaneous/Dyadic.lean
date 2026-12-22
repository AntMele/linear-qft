import HexagonV2.Simultaneous.Optimal

/-!
# Integer precision and exponential accuracy

At error 2⁻ᵐ the precision is exactly m. The data-channel lower bound
is n + m − 5. The same circuit must clear the stronger threshold
n + 2m − 4 because it also satisfies the joint guarantee.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

theorem dyadic_log (m : ℕ) : Real.logb 2 (1 / (1/(2:ℝ)^m)) = (m:ℝ) := by
  rw [one_div_one_div,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

theorem dyadic_precision (m : ℕ) : precision (1/(2:ℝ)^m) = m := by
  rw [precision,dyadic_log,Nat.ceil_natCast]

/-- At a prescribed positive number of precision bits, these inequalities
hold for each target separately. The middle terms compare the chosen
circuit to the two unrestricted minima. -/
structure DyadicBounds (v : Numbered w) (e : Pos A ≃ Fin w) (V : Sq A)
    (n m C : ℕ) : Prop where
  optimal : SimultaneousBounds v e V n C (1/(2:ℝ)^m)
  gates : n+m ≤ minimum e V (1/(2:ℝ)^m) + 5 ∧
    minimum e V (1/(2:ℝ)^m) ≤ v.gates.length ∧ v.gates.length ≤ C*(n+m)
  joint : n+2*m ≤ v.gates.length + 4
  depth : Nat.clog 2 (n+m) ≤ minimumDepth e V (1/(2:ℝ)^m) + 5 ∧
    minimumDepth e V (1/(2:ℝ)^m) ≤ v.layers.length ∧
    v.layers.length ≤ C*Nat.clog 2 (n+m)
  wires : w + v.auxiliary ≤ C*(n+m)

variable {v : Numbered w}

theorem SimultaneousBounds.dyadic (h : SimultaneousBounds v e V n C (1/(2:ℝ)^m)) :
    DyadicBounds v e V n m C := by
  have hh := h.estimates
  rw [dyadic_precision] at hh
  have hj := (h.lower.joint _ _ h.meets.joint).2
  rw [dyadic_log] at hj
  refine ⟨h,hh.1,?_,hh.2.1,hh.2.2⟩
  exact_mod_cast (show (n:ℝ)+2*m ≤ v.gates.length+4 by linarith)

/-- In particular, m = n gives linear size and logarithmic depth on the
same circuit. The cost of the selected list is at least 3n − 4. -/
theorem DyadicBounds.exponential (h : DyadicBounds v e V n n C) :
    let ε := 1/(2:ℝ)^n
    (2*n ≤ minimum e V ε + 5 ∧ minimum e V ε ≤ v.gates.length ∧
      3*n ≤ v.gates.length + 4 ∧ v.gates.length ≤ 2*C*n) ∧
    (Nat.clog 2 (2*n) ≤ minimumDepth e V ε + 5 ∧
      minimumDepth e V ε ≤ v.layers.length ∧ v.layers.length ≤ C*Nat.clog 2 (2*n)) ∧
    w + v.auxiliary ≤ 2*C*n ∧ Meets v.gates e V ε := by
  have he : C*(n+n) = 2*C*n := by ring
  obtain ⟨hg,hm,hl⟩ := h.gates
  have hj := h.joint
  exact ⟨⟨by rw [two_mul]; exact hg,hm,by omega,hl.trans_eq he⟩,
    by rw [two_mul]; exact h.depth,h.wires.trans_eq he,h.optimal.meets⟩

end HexagonV2
