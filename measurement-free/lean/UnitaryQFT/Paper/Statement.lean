import UnitaryQFT.Paper.Construction
import UnitaryQFT.Circuit.Alphabet

/-!
# Resource bounds for the QFT and its controlled version

All occurrences of Synthesis below are explicit hypotheses. This file
counts gates and all work qubits in a single H, T, CNOT circuit. It does
not assert a bound on the time needed to generate that circuit.
-/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
variable {n m K G g a : ℕ} {ε : ℝ}

/-- The two work registers may be discarded, whereas the additional
scratch space counted by Alphabet is returned exactly to zero. -/
def Implements (V : Sq A) (ε : ℝ) (g a : ℕ) : Prop :=
  ∃ (P w s : ℕ) (W : Sq (A × (Word P × Word w))),
    P + w + s ≤ a ∧ Alphabet W g s ∧
    ‖W * init A ((0 : Word P),(0 : Word w)) -
      init A ((0 : Word P),(0 : Word w)) * V‖ ≤ ε/2 ∧
    (reduced W (0,0)).TP ∧ Process.diamond (reduced W (0,0)) (Process.single V) ≤ ε

theorem Implements.mono {V : Sq A} {g' a' : ℕ}
    (h : Implements V ε g a) (hg : g ≤ g') (ha : a ≤ a') : Implements V ε g' a' := by
  obtain ⟨P,w,s,W,hw,hW,he⟩ := h
  exact ⟨P,w,s,W,hw.trans ha,hW.mono hg le_rfl,he⟩

theorem Implements.lower (h : Implements (qft n) ε g a) (he : ε < 1) : n ≤ g := by
  obtain ⟨_,_,_,_,_,hW,_,_,hd⟩ := h
  exact gate_lower hW.discrete (hd.trans_lt he)

def Both (n : ℕ) (ε : ℝ) (g a : ℕ) : Prop :=
  Implements (qft n) ε g a ∧ Implements (ctrl (qft n)) ε g a

theorem Target.both (h : Target n m K G ε) :
    Both n ε (360 * gateFactor K G * (n+m)) (2 * workFactor K G * bits n m + 1) := by
  have hc := control_target h
  constructor
  · obtain ⟨P,w,W,hw,hW,_,he,hd⟩ := h
    refine ⟨P,w,_,W,?_,(Alphabet.of_gates hW).mono ?_ le_rfl,he,?_,hd⟩
    · rw [mul_assoc]; omega
    · rw [mul_assoc]; omega
    · exact (Process.TP.single (hW.iso.mul (init_iso _))).seq readRight_tp
  · obtain ⟨P,w,W,hw,hW,_,he,hd⟩ := hc
    refine ⟨P,w,_,W,?_,(Alphabet.of_gates hW).mono ?_ le_rfl,he,?_,hd⟩
    · rw [mul_assoc]; omega
    · rw [mul_assoc]; omega
    · exact (Process.TP.single (hW.iso.mul (init_iso _))).seq readRight_tp

/-- The constants are independent of both input length and accuracy. -/
theorem conditional_upper (h : Synthesis K G) (hk : 0 < K) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (C * (n + precision ε)) (C * (precision ε + Nat.clog 2 (2*n))) := by
  let k := 8*(2*K+64)
  let t := calibratedFactor G
  refine ⟨360 * gateFactor k t + (2 * workFactor k t + 1), ?_⟩
  intro n hn ε hε
  have hr : Target n (precision ε) k t ε := (paper_reduction h hk hn hε).1
  obtain ⟨ha,hb⟩ := hr.both
  have hp := (bit_range hn (precision ε)).1
  constructor
  · apply ha.mono
    · exact Nat.mul_le_mul_right _ (by omega)
    · change _ ≤ _ * bits n (precision ε)
      rw [add_mul, add_mul, one_mul]
      omega
  · apply hb.mono
    · exact Nat.mul_le_mul_right _ (by omega)
    · change _ ≤ _ * bits n (precision ε)
      rw [add_mul, add_mul, one_mul]
      omega

/-- At error 2⁻ⁿ a single constant bounds both costs by Cn. -/
theorem conditional_exponential (h : Synthesis K G) (hk : 0 < K) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → Both n (1 / (2:ℝ)^n) (C*n) (C*n) := by
  let k := 8*(2*K+64)
  let t := calibratedFactor G
  refine ⟨720 * gateFactor k t + 4 * workFactor k t + 1, ?_⟩
  intro n hn
  have hs : Short k t := short_of_layers (layers_of_synthesis h hk) (by omega)
  obtain ⟨ha,hb⟩ := (exponential_accuracy hs (by unfold k; omega) hn).both
  have hf := Nat.mul_le_mul_left (2 * workFactor k t) (bit_range hn n).2
  constructor
  · exact ha.mono (by nlinarith) (by nlinarith)
  · exact hb.mono (by nlinarith) (by nlinarith)

end UnitaryQFT
