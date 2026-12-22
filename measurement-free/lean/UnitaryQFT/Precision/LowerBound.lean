import UnitaryQFT.Precision.Tests
import UnitaryQFT.Paper.Linear

/-! # The gate lower bound at arbitrary precision

The diamond error refers only to the data after discarding the work
register. The stronger estimate uses the joint operator error instead.
In both cases the number of work qubits is unrestricted. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit LinearQFT.Compiler
open scoped Matrix.Norms.L2Operator

variable {B : Type} [Reg B] [Fintype B] [DecidableEq B]
  {n g a : ℕ} {ε : ℝ} {z : B}

namespace Precision

private theorem logarithm {j b : ℕ} (hε : 0 < ε)
    (h : (2:ℝ)^n ≤ 2^(g+b) * ε^j) :
    (n:ℝ) + j * Real.logb 2 (1/ε) - b ≤ g := by
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_pow,Real.logb_self_eq_one (by norm_num),Nat.cast_add] at hh
  rw [one_div,Real.logb_inv]
  linarith

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {V : Sq A} {U : Sq (A × B)}

theorem Tests.diamond (T : Tests n V) (hε : 0 < ε) (he : ε < 1)
    (h : Discrete U g) (hd : Process.diamond (reduced U z) (Process.single V) ≤ ε) :
    n ≤ g ∧ (n:ℝ) + Real.logb 2 (1/ε) - 5 ≤ g := by
  obtain ⟨hg,hq⟩ := T.diamond_raw h he hd
  refine ⟨hg,?_⟩
  simpa using logarithm (j:=1) (g:=g) (b:=5) (n:=n) hε (by simpa using hq)

theorem Tests.joint (T : Tests n V) (hε : 0 < ε) (he : ε < 1)
    (h : Discrete U g) (hj : ‖U * init A z - init A z * V‖ ≤ ε/2) :
    n ≤ g ∧ (n:ℝ) + 2 * Real.logb 2 (1/ε) - 4 ≤ g := by
  obtain ⟨hg,hq⟩ := T.joint_raw h hε he hj
  exact ⟨hg,by simpa using logarithm hε hq⟩

end Precision

/-- Appendix N. Diamond error at most ε after discarding all work qubits. -/
theorem precision_lower (hn : 4 ≤ n) (hε : 0 < ε) (he : ε < 1)
    {W : Sq (Word n × B)} (h : Discrete W g)
    (hd : Process.diamond (reduced W z) (fourierChannel n) ≤ ε) :
    n ≤ g ∧ (n:ℝ) + Real.logb 2 (1/ε) - 5 ≤ g :=
  (Precision.ordinary hn).diamond hε he h hd

/-- Appendix N. The stronger bound requires only the joint error hypothesis. -/
theorem precision_joint_lower (hn : 4 ≤ n) (hε : 0 < ε) (he : ε < 1)
    {W : Sq (Word n × B)} (h : Discrete W g)
    (hj : ‖W * init (Word n) z - init (Word n) z * qft n‖ ≤ ε/2) :
    n ≤ g ∧ (n:ℝ) + 2 * Real.logb 2 (1/ε) - 4 ≤ g :=
  (Precision.ordinary hn).joint hε he h hj

theorem controlled_precision_lower (hn : 4 ≤ n) (hε : 0 < ε) (he : ε < 1)
    {W : Sq ((Bool × Word n) × B)} (h : Discrete W g)
    (hd : Process.diamond (reduced W z) (Process.single (ctrl (qft n))) ≤ ε) :
    n ≤ g ∧ (n:ℝ) + Real.logb 2 (1/ε) - 5 ≤ g :=
  (Precision.controlled hn).diamond hε he h hd

theorem controlled_precision_joint_lower (hn : 4 ≤ n) (hε : 0 < ε) (he : ε < 1)
    {W : Sq ((Bool × Word n) × B)} (h : Discrete W g)
    (hj : ‖W * init (Bool × Word n) z - init (Bool × Word n) z * ctrl (qft n)‖ ≤ ε/2) :
    n ≤ g ∧ (n:ℝ) + 2 * Real.logb 2 (1/ε) - 4 ≤ g :=
  (Precision.controlled hn).joint hε he h hj

/-- The gate count for the joint guarantee of Theorem I.1. -/
theorem either_precision_joint (hn : 4 ≤ n) (hε : 0 < ε) (he : ε < 1)
    (h : Implements (qft n) ε g a ∨ Implements (ctrl (qft n)) ε g a) :
    n ≤ g ∧ (n:ℝ) + 2 * Real.logb 2 (1/ε) - 4 ≤ g := by
  rcases h with ⟨_,_,_,_,_,hW,hj,_⟩ | ⟨_,_,_,_,_,hW,hj,_⟩
  · exact precision_joint_lower hn hε he hW.discrete hj
  · exact controlled_precision_joint_lower hn hε he hW.discrete hj

/-- Even the data-only guarantee forces at least a constant times
n + ⌈log₂(1/ε)⌉ gates. Work qubits may be discarded. -/
def GateLower {A : Type} [Reg A] [Fintype A] [DecidableEq A] (V : Sq A)
    (ε : ℝ) (cost : ℕ) : Prop :=
  ∀ (B : Type) [Reg B] [Fintype B] [DecidableEq B] (z : B) (U : Sq (A × B)) (g : ℕ),
    Discrete U g → Process.diamond (reduced U z) (Process.single V) ≤ ε → cost ≤ 3*g

theorem Precision.Tests.lower {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    {V : Sq A} (T : Precision.Tests n V) (hn : 4 ≤ n) (hε : 0 < ε) (he : ε < 1) :
    GateLower V ε (n + precision ε) := by
  intro B _ _ _ z U g h hd
  obtain ⟨hg,hq⟩ := T.diamond hε he h hd
  have h' : precision ε ≤ g+5-n := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_ofNat]
    linarith
  omega

/-- Matching bounds, uniform in n and ε, for the gate count in
Theorem I.1. The classical time to list the gates is a separate claim. -/
theorem optimal_precision :
    ∃ C : ℕ, ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      Both n ε (C * (n + precision ε)) (C * (precision ε + Nat.clog 2 (2*n))) ∧
      GateLower (qft n) ε (n + precision ε) ∧
      GateLower (ctrl (qft n)) ε (n + precision ε) := by
  obtain ⟨C,h⟩ := linear_gate_bound
  exact ⟨C, fun n hn ε hε he => ⟨h n (by omega) ε hε,
    (Precision.ordinary hn).lower hn hε he,(Precision.controlled hn).lower hn hε he⟩⟩

end UnitaryQFT
