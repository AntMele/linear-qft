import HexagonV2.Gates.Minimum
import HexagonV2.Gates.Layers
import UnitaryQFT.Sandwich.Algorithm

/-!
# Optimal gate count for the ordinary and controlled QFT

We count the instructions in the printed circuit. The upper bound
also controls the workspace, a serial schedule and the joint error.
The matching lower bound assumes only a data-channel guarantee.

This proof uses the previously verified short-transform generator.
It does not rely on an upper bound on the running time of that generator.
-/
namespace HexagonV2
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired.Sandwich

variable {n C : ℕ} {ε : ℝ}

/-- The two lists have their control (if present) and data on the input
wires. All remaining wires are initialized to zero. -/
structure Serial (v : Listing.Output n) (m C : ℕ) (ε : ℝ) : Prop where
  space : v.workBits + 1 ≤ C * (m + Nat.clog 2 (2*n))
  gates : v.plain.length ≤ C * (n+m)
  controlGates : v.controlled.length ≤ C * (n+m)
  depth : Scheduled v.plain (C * (n+m))
  controlDepth : Scheduled v.controlled (C * (n+m))
  plain : Meets v.plain (plainWires n) (qft n) ε
  controlled : Meets v.controlled (controlledWires n) (ctrl (qft n)) ε
  decode : Binary.decode _ v.streams.1 = some v.plain
  decodeControl : Binary.decode _ v.streams.2 = some v.controlled

theorem serial_of_valid {v : Listing.Output n} {m : ℕ} (h : v.Valid m C ε) :
    Serial v m C ε := by
  obtain ⟨ha,hg,hc,hp,hq,hb,hs⟩ := h
  exact ⟨ha,hg,hc,serial _ hg,serial _ hc,hp,hq,hb,hs⟩

/-- Only the integer size and precision are inputs to the generator.
The same pair of output lists works for every ε at least 2⁻ᵐ. -/
theorem serial_generator :
    ∃ (C : ℕ) (gen : ∀ n : ℕ, ℕ → 0 < n → Listing.Output n),
      ∀ n m : ℕ, ∀ hn : 0 < n, ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
        Serial (gen n m hn) m C ε := by
  obtain ⟨t⟩ := family
  exact ⟨t.budget,t.program,fun _ _ hn _ he => serial_of_valid (t.correct hn he)⟩

/-- The gate minima are taken over *all* lists and work widths, including
ones that do not return their auxiliary qubits to zero. -/
theorem gate_count :
    ∃ C : ℕ, ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      Optimal (plainWires n) (qft n) n C ε ∧
      Optimal (controlledWires n) (ctrl (qft n)) n C ε ∧
      ∃ v : Listing.Output n, Serial v (precision ε) C ε := by
  obtain ⟨C,gen,h⟩ := serial_generator
  refine ⟨C,fun n hn ε hp he => ?_⟩
  have hs := h n _ (by omega) ε (precision_spec hp)
  exact ⟨optimal_of_list (Precision.ordinary hn) hn hp he hs.gates hs.plain.diamond,
    optimal_of_list (Precision.controlled hn) hn hp he hs.controlGates hs.controlled.diamond,
    _,hs⟩

/-- In particular, at error 2⁻ⁿ the cost of each circuit lies between
2n − 5 and a fixed multiple of n. -/
theorem exponential_accuracy :
    ∃ K : ℕ, ∀ n : ℕ, 4 ≤ n →
      let ε : ℝ := 1/2^n
      let g := minimum (plainWires n) (qft n) ε
      let h := minimum (controlledWires n) (ctrl (qft n)) ε
      (2*n ≤ g+5 ∧ g ≤ K*n) ∧ (2*n ≤ h+5 ∧ h ≤ K*n) := by
  obtain ⟨C,h⟩ := gate_count
  refine ⟨C*2,fun n hn => ?_⟩
  have lt : 1/(2:ℝ)^n < 1 := by
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨hp,hc,_⟩ := h n hn _ (by positivity) lt
  have hl : Real.logb 2 (1 / (1/(2:ℝ)^n)) = (n:ℝ) := by
    rw [one_div_one_div,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  have hm : precision (1/(2:ℝ)^n) = n := by rw [precision,hl,Nat.ceil_natCast]
  have aux {g : ℕ} (h₁ : (n : ℝ) + Real.logb 2 (1 / (1/(2:ℝ)^n)) - 5 ≤ g)
      (h₂ : g ≤ C*(n+precision (1/(2:ℝ)^n))) : 2*n ≤ g+5 ∧ g ≤ C*2*n := by
    rw [hl] at h₁
    rw [hm,← two_mul,← mul_assoc] at h₂
    exact ⟨by exact_mod_cast (show 2*(n:ℝ) ≤ g+5 by linarith),h₂⟩
  exact ⟨aux hp.additive hp.upper,aux hc.additive hc.upper⟩

end HexagonV2
