import LinearQFT.Paper.CliffordT
import LinearQFT.Hardware.Addressed

/-!
Physical form of the Clifford+T claim. The output qubits occupy the
original data positions. Even the random bits are produced by reset,
Hadamard and measurement. The cost counts every one of these pulses.
-/

namespace LinearQFT
open Hardware Filter Polynomial

theorem addressed_clifford_t_regime {ε : ℕ → ℝ} (he : PolynomialRegime ε) :
    ∃ G A : ℕ, ∀ᶠ n in atTop, ∃ H : Process (Word n) (Word n),
      H.TP ∧ H.DiamondLE (fourierChannel n) (ε n) ∧ Addressed H (G*n) (A*n) := by
  obtain ⟨g,hg⟩ := clifford_t_regime he
  refine ⟨g+10,g+2,?_⟩
  filter_upwards [hg] with n hn
  obtain ⟨F,hF,_,herr⟩ := hn
  obtain ⟨H,hp,heq,hw⟩ := addressed hF
  rw [add_mul,add_mul]
  exact ⟨H,hp,(heq.triangle herr).mono (by simp),hw⟩

theorem addressed_clifford_t_qft (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    ∃ G A : ℕ, ∀ᶠ n in atTop, ∃ H : Process (Word n) (Word n),
      H.TP ∧ H.DiamondLE (fourierChannel n) (p.eval (n:ℝ))⁻¹ ∧
      Addressed H (G*n) (A*n) :=
  addressed_clifford_t_regime (inverse_polynomial p hd hl)

end LinearQFT
