import Bridge.Physical
import Bridge.AllTests
import Specialization
import LinearQFT.Uniform.Results
import LinearQFT.Paper.Quantum

/-!
Compile the scheduled QFT into an adaptive Clifford+T circuit. We reserve
half the requested error for the QFT and half for the compilation.
-/
namespace LinearQFT.Bridge
open Circuit Filter Polynomial LinearQFT.Uniform Factory Scaling ConstOverheadCompile.Main

private theorem compiler_error {n g d : ℕ} {ε : ℝ} (h : Accuracy n d ε)
    (hn : 1 ≤ n) (hg : 1 ≤ g) : 1 / (2 * ((g*n : ℕ) : ℝ)^(d+1)) ≤ ε/2 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hgn : (n : ℝ) ≤ ((g*n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left n hg
  have hpos : 0 < ((g*n : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one (hn'.trans hgn)
  rw [div_le_iff₀ (by positivity)]
  calc
    1 ≤ (n:ℝ)^d * ε := h.2.2
    _ ≤ ((g*n : ℕ) : ℝ)^(d+1) * ε :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hgn d).trans
        (pow_le_pow_right₀ (hn'.trans hgn) (Nat.le_succ d))) h.1.le
    _ = ε/2 * (2 * ((g*n : ℕ) : ℝ)^(d+1)) := by ring

/-- The compiler adds at most ε/2 to the error of the scheduled process.
The same compiled circuit has error at most ε relative to the exact QFT. -/
theorem compile_scheduled (S : Setup) (d : ℕ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ (hn : 0 < n) (ε : ℝ), Accuracy n d ε →
      ∃ (a : ℕ) (B : AdaptiveCircuit CliffordT (n+a)),
        (B.maxGates : ℝ) ≤ C*n ∧
        (asProcess B).DiamondLE (Uniform.channel S d n hn) (ε/2) ∧
        (asProcess B).DiamondLE (fourierChannel n) ε := by
  let g := 2 * (gateFactor S d + coinFactor S d) + 1
  have hg : 1 ≤ g := Nat.succ_pos _
  obtain ⟨C,hC⟩ := Prove2Me.compile_linear g (d+1) (Nat.succ_pos d)
  refine ⟨C,?_⟩
  filter_upwards [bits_pow_eventually 2, bits_pow_eventually 3] with n h2 h3 hn ε h
  let s := layout d n hn
  have he := scheduled_accuracy S h s
  obtain ⟨A,hA,hK⟩ := physical (scheduled_scaling S s h2 h3)
  have hgate : A.maxGates ≤ g*n := by
    refine hA.trans (le_of_eq ?_)
    unfold g
    ring
  obtain ⟨b,B,hB,hc⟩ := hC n _ (Nat.mul_pos hg hn) A hgate
  obtain ⟨D,hD,hq⟩ := output (A := A) (B := B) hK hc
  have ha : (asProcess D).DiamondLE (scheduled S s) (ε/2) := by
    refine (all_tests (by positivity) ?_).mono (compiler_error h hn hg)
    intro m X hX
    rw [asProcess_native]
    exact hq m X hX
  exact ⟨_,D,(Nat.cast_le.mpr hD).trans hB,ha,(ha.triangle he).mono (by linarith)⟩

/-- The worst-case gate count and the diamond error in both conventions. -/
theorem clifford_t_qft (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (a : ℕ) (B : AdaptiveCircuit CliffordT (n+a)),
      (B.maxGates : ℝ) ≤ C*n ∧
      (asProcess B).diamond (fourierChannel n) ≤ (p.eval (n:ℝ))⁻¹ ∧
      DiamondClose B.dataChannelRef (qftTarget n) (p.eval (n:ℝ))⁻¹ := by
  obtain ⟨d,hε⟩ := inverse_polynomial p hd hl
  obtain ⟨E⟩ := Expanders.lossless
  obtain ⟨C,hC⟩ := compile_scheduled (Setup.ofFamily E) d
  refine ⟨C,?_⟩
  filter_upwards [hε, hC, eventually_ge_atTop 1] with n h hn hpos
  obtain ⟨a,B,hB,_,he⟩ := hn hpos _ h
  refine ⟨a,B,hB,supremum_bound he,?_⟩
  intro m X hX
  rw [← asProcess_native B X, ← qft_native]
  exact (NormCheck.standard _ _).mp (native_distance he hX)

end LinearQFT.Bridge
