import HexagonV2.Simultaneous.Optimal

/-!
# Bounds with base-two real logarithms

For n ≥ 4, rounding the precision up and then taking an integer
ceiling logarithm changes each resource scale by at most a factor
of two. This gives bounds in the same variables as the asymptotic
statement of the theorem.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

private theorem log_clog {N : ℕ} (hN : 2 ≤ N) :
    Real.logb 2 (N:ℝ) ≤ ↑(Nat.clog 2 N) ∧
    (Nat.clog 2 N:ℝ) ≤ Real.logb 2 (N:ℝ) + 1 := by
  have hb : (1:ℝ) < 2 := by norm_num
  have hl : 0 < (N:ℝ) := by positivity
  have hm : (N:ℝ) ≤ 2^Nat.clog 2 N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  have hu : (2:ℝ)^(Nat.clog 2 N).pred ≤ N := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hN).le
  have hx := Real.logb_le_logb_of_le hb hl hm
  have hy := Real.logb_le_logb_of_le hb (by positivity) hu
  rw [Real.logb_pow,Real.logb_self_eq_one hb,mul_one] at hx hy
  refine ⟨hx,?_⟩
  rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hN),Nat.cast_succ]
  exact add_le_add_right hy 1

theorem precision_scales (hn : 4 ≤ n) (hp : 0 < ε) (he : ε < 1) :
    let x := (n:ℝ) + Real.logb 2 (1/ε)
    x ≤ ↑(n + precision ε) ∧ (↑(n + precision ε):ℝ) ≤ 2*x ∧
    Real.logb 2 x ≤ ↑(Nat.clog 2 (n + precision ε)) ∧
    (↑(Nat.clog 2 (n + precision ε)):ℝ) ≤ 2 * Real.logb 2 x := by
  intro x
  have hb : (1:ℝ) < 2 := by norm_num
  have hy : 0 ≤ Real.logb 2 (1/ε) :=
    Real.logb_nonneg hb ((le_div_iff₀ hp).mpr (by simpa using he.le))
  have hx : 4 ≤ x := (show 4 ≤ (n:ℝ) by exact_mod_cast hn).trans
    (le_add_of_nonneg_right hy)
  have hl : x ≤ ↑(n + precision ε) := by
    rw [Nat.cast_add]
    exact add_le_add_left (Nat.le_ceil (Real.logb 2 (1/ε))) (n:ℝ)
  have hu : (↑(n + precision ε):ℝ) ≤ 2*x := by
    unfold x precision
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one hy]
  have hl' : 2 ≤ Real.logb 2 x := by
    have hh := Real.logb_le_logb_of_le hb (by norm_num : (0:ℝ) < 2^2)
      (by norm_num; exact hx : (2:ℝ)^2 ≤ x)
    rw [Real.logb_pow,Real.logb_self_eq_one hb] at hh
    norm_num at hh
    exact hh
  obtain ⟨h₁,h₂⟩ := log_clog (show 2 ≤ n + precision ε by omega)
  refine ⟨hl,hu,(Real.logb_le_logb_of_le hb (by linarith) hl).trans h₁,?_⟩
  have hh := Real.logb_le_logb_of_le hb (by linarith) hu
  rw [Real.logb_mul (by norm_num) (by linarith : x ≠ 0),Real.logb_self_eq_one hb] at hh
  linarith

/-- Both minima and the costs of the very same scheduled gate list are
bounded on the real logarithmic scales. -/
theorem SimultaneousBounds.real {v : Numbered w} (h : SimultaneousBounds v e V n C ε)
    (hn : 4 ≤ n) (hp : 0 < ε) (he : ε < 1) :
    let x := (n:ℝ) + Real.logb 2 (1/ε)
    (x ≤ 3*(minimum e V ε:ℝ) ∧ minimum e V ε ≤ v.gates.length ∧
      (v.gates.length:ℝ) ≤ 2*C*x) ∧
    (Real.logb 2 x ≤ 6*(minimumDepth e V ε:ℝ) ∧ minimumDepth e V ε ≤ v.layers.length ∧
      (v.layers.length:ℝ) ≤ 2*C*Real.logb 2 x) ∧
    (↑(w + v.auxiliary):ℝ) ≤ 2*C*x := by
  intro x
  obtain ⟨h₁,h₂,h₃,h₄⟩ := precision_scales hn hp he
  have scale {u v : ℕ} {r : ℝ} (hu : u ≤ C*v) (hv : (v:ℝ) ≤ 2*r) :
      (u:ℝ) ≤ 2*C*r := by
    calc
      _ ≤ C*(v:ℝ) := by exact_mod_cast hu
      _ ≤ C*(2*r) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by ring
  exact ⟨⟨h₁.trans (by exact_mod_cast h.gates.lower),h.estimates.1.2.1,scale h.circuit.gates h₂⟩,
    ⟨h₃.trans (by exact_mod_cast h.depth.lower),h.estimates.2.1.2.1,scale h.schedule h₄⟩,
    scale h.circuit.wires h₂⟩

end HexagonV2
