import UnitaryQFT.TCount.Alphabet
import UnitaryQFT.TCount.Expectation
import UnitaryQFT.TCount.Measurement
import UnitaryQFT.Paper.Linear

/-! Theorem I.2, including the same quantum-channel guarantee as Theorem I.1. -/
noncomputable section
namespace UnitaryQFT
open Matrix Finset LinearQFT
open scoped ENNReal
namespace TCount

variable {n g a : ℕ} {ι : Type} {ε : ℝ}

/-- Refine discarding the work qubits into computational-basis outcomes.
Every history has the same T count as the original unitary circuit. -/
theorem upper (h : Implements (qft n) ε g a) :
    ∃ (ι : Type) (_ : Fintype ι) (P : Protocol n ι),
      Process.diamond P.channel (fourierChannel n) ≤ ε ∧
        (∀ i, P.t i ≤ g) ∧ P.worst ≤ g := by
  obtain ⟨p,w,_,U,_,ha,_,ht,hd⟩ := h
  obtain ⟨k,hk,hU⟩ := discrete_run ha.discrete
  let z : Word p × Word w := (0,0)
  let Φ := reduced U z
  have hh (i : Φ.Outcome) : Run (words n) (words n) k (Φ.K i) := by
    rcases i with ⟨_,j⟩
    change Word p × Word w at j
    have hr := ((prepare_reg (Word n) z).seq hU).seq (read_many (Word n) j)
    rw [zero_add,add_zero] at hr
    exact hr
  let P : Protocol n Φ.Outcome :=
    { K := Φ.K
      t := fun _ => k
      history := hh
      channel := Φ
      tp := ht
      law := by
        intro v M
        simp only [Process.act,Matrix.mul_sum,trace_sum,Complex.re_sum,pure_evolve]
        exact hasSum_fintype _ }
  exact ⟨_,inferInstance,P,hd,fun _ => hk,P.worst_le_of_cap (fun _ => hk)⟩

end TCount

/-- A unitary upper bound, a per-run cap, and a matching adaptive
lower bound averaged over the maximally mixed input. Neither the number
of histories nor their T costs need be bounded for the lower bound. -/
theorem optimal_adaptive_T :
    ∃ C : ℕ, ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      let size := n + precision ε
      Implements (qft n) ε (C * size) (C * (precision ε + Nat.clog 2 (2*n))) ∧
      (∃ (ι : Type) (_ : Fintype ι) (P : TCount.Protocol n ι),
        Process.diamond P.channel (fourierChannel n) ≤ ε ∧
        (∀ i, P.t i ≤ C * size) ∧ P.worst ≤ (↑(C * size : ℕ) : ℝ≥0∞)) ∧
      ∀ (ι : Type) (P : TCount.Protocol n ι),
        Process.diamond P.channel (fourierChannel n) ≤ ε →
        (size : ℝ≥0∞) ≤ TCount.constant * P.expected ∧ P.expected ≤ P.worst := by
  obtain ⟨C,hC⟩ := linear_gate_bound
  refine ⟨C,fun n hn ε hε he => ?_⟩
  have h := (hC n (by omega) ε hε).1
  exact ⟨h,TCount.upper h,fun _ P hd =>
    ⟨P.expected_lower hn hε he hd,P.expected_le_worst⟩⟩

end UnitaryQFT
