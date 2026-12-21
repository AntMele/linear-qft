import UnitaryQFT.Classical.Targets
import UnitaryQFT.Classical.Binary

/-! A uniform, exhaustive generator. No size constant, circuit, or
real-valued input is passed to the program. Termination follows
from the linear gate theorem applied with one extra bit of accuracy.
The cost of *finding* the lists is not bounded by the cost of writing them. -/
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Circuit

namespace Generate
variable {n m d : ℕ}

def trial {A : Type} {w : ℕ} (D : TargetData A n w) (m d : ℕ) :=
  D.candidate m (d * (n+m)) (d * bits n m)

def succeeds {A : Type} {w : ℕ} (D : TargetData A n w) (m d : ℕ) : Bool :=
  let gs := trial D m d
  decide (gs.length ≤ d*(n+m)) && D.accept m gs

def both (n m d : ℕ) : Bool :=
  succeeds (plainData n) m d && succeeds (controlledData n) m d

theorem sufficient :
    ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∀ m : ℕ, both n m d = true := by
  obtain ⟨C,h⟩ := linear_gate_bound
  refine ⟨C*2,fun n hn m => ?_⟩
  have hp : precision (1/(2:ℝ)^(m+1)) = m+1 := by
    rw [precision,one_div,one_div,inv_inv,Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one,Nat.ceil_natCast]
  obtain ⟨h₀,h₁⟩ := h n hn (1/(2:ℝ)^(m+1)) (by positivity)
  rw [hp] at h₀ h₁
  have hg : C * (n + (m+1)) ≤ C*2 * (n+m) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have ha : C * (m+1+Nat.clog 2 (2*n)) ≤ C*2 * bits n m := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have := (bit_range hn m).1
    unfold bits at *
    omega
  simp only [both, succeeds, trial, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨(plain_valid n).complete_search (h₀.mono hg ha),
    (controlled_valid n).complete_search (h₁.mono hg ha)⟩

theorem termination (hn : 0 < n) (m : ℕ) : ∃ d, both n m d = true := by
  obtain ⟨d,hd⟩ := sufficient
  exact ⟨d,hd n hn m⟩

/-- Try successive budgets from zero. The termination proof is erased. -/
def budget (n m : ℕ) : ℕ :=
  if hn : 0 < n then Nat.find (termination hn m) else 0

def aux (n m : ℕ) := budget n m * bits n m
def plain (n m : ℕ) : List (Gate (n + aux n m)) :=
  trial (plainData n) m (budget n m)
def controlled (n m : ℕ) : List (Gate (1+n + aux n m)) :=
  trial (controlledData n) m (budget n m)

theorem succeeds_budget (hn : 0 < n) (m : ℕ) : both n m (budget n m) = true := by
  rw [budget,dif_pos hn]
  exact Nat.find_spec (termination hn m)

theorem bounded :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ m : ℕ, budget n m ≤ C := by
  obtain ⟨C,h⟩ := sufficient
  refine ⟨C,fun n hn m => ?_⟩
  rw [budget,dif_pos hn]
  exact Nat.find_min' (termination hn m) (h n hn m)

theorem correct (hn : 0 < n) (m : ℕ) :
    (plain n m).length ≤ budget n m * (n+m) ∧
    (controlled n m).length ≤ budget n m * (n+m) ∧
    Accurate (plain n m) (loadWith (plainWires n) (aux n m)) (qft n) (1/2^m) ∧
    Accurate (controlled n m) (loadWith (controlledWires n) (aux n m))
      (ctrl (qft n)) (1/2^m) := by
  have hh := succeeds_budget hn m
  simp only [both, succeeds, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨hh.1.1, hh.2.1, (plain_valid n).sound _ hh.1.2, (controlled_valid n).sound _ hh.2.2⟩

end Generate
end UnitaryQFT.Preprocessing
