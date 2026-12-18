import LinearQFT.Scaling.Quantum
import Mathlib.Analysis.Polynomial.Basic

/-!
The quantum part of Theorem I.1. The input to the proof is a lossless
expander family. The bandwidth, number of rounds, block sizes and all
consumer and factory operations are fixed by the construction.
-/

noncomputable section
namespace LinearQFT
open Filter Polynomial Circuit Factory Scaling

theorem inverse_polynomial (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    PolynomialRegime (fun n => (p.eval (n:ℝ))⁻¹) := by
  let d := p.natDegree + 1
  have he : p.degree < ((X:ℝ[X])^d).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  have hp := p.tendsto_atTop_of_leadingCoeff_nonneg hd hl
  have hh := p.div_tendsto_zero_of_degree_lt _ he
  refine ⟨d, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (hp.eventually (eventually_gt_atTop 1)),
    tendsto_natCast_atTop_atTop.eventually (hh.eventually_lt_const zero_lt_one)] with n hn h h'
  rw [eval_X_pow,div_lt_iff₀ (by positivity),one_mul] at h'
  refine ⟨by positivity, inv_lt_one_of_one_lt₀ h, ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith : 0 < eval (n:ℝ) p), one_mul]
  exact h'.le

/-- All statements concern the same F. The lower bound ranges over the
more permissive local-history model of Appendix D. -/
def QuantumConclusion (n : ℕ) (ε : ℝ) (g a r P : ℕ) : Prop :=
  (∃ F : Process (Word n) (Word n), F.TP ∧ F.DiamondLE (fourierChannel n) (ε/2) ∧
    Program P F g (n+a) r) ∧
  (∀ (G : Process (Word n) (Word n)) (q : ℕ), Locality.RunsIn G q →
    G.DiamondLE (fourierChannel n) ε → n ≤ 2*q)

theorem quantum_regime (E : Decoder.Family) {ε : ℕ → ℝ} (he : PolynomialRegime ε) :
    ∃ G A R P : ℕ, ∀ᶠ n in atTop,
      QuantumConclusion n (ε n) (G*n) (A*bits n^2) (R*n) (P*bits n) := by
  obtain ⟨d,hd⟩ := he
  let S := Setup.ofFamily E
  refine ⟨gateFactor S d,spaceFactor S d,coinFactor S d,factor S d+1,?_⟩
  filter_upwards [hd, eventually_gt_atTop 0, bits_pow_eventually 2, bits_pow_eventually 3]
    with n h hn h2 h3
  have hh := finite_accuracy S hn h.1 h.2.1.le
  exact ⟨⟨_,hh.1,hh.2,scaled_program S h hn h2 h3⟩,
    fun _ _ hr ha => adaptive_lower_bound hr ha h.2.1⟩

theorem quantum_inverse_polynomial (E : Decoder.Family) (p : ℝ[X]) (hd : 0 < p.degree)
    (hl : 0 ≤ p.leadingCoeff) :
    ∃ G A R P : ℕ, ∀ᶠ n in atTop,
      QuantumConclusion n (p.eval (n:ℝ))⁻¹ (G*n) (A*bits n^2) (R*n) (P*bits n) :=
  quantum_regime E (inverse_polynomial p hd hl)

end LinearQFT
