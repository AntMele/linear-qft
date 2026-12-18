import LinearQFT.Compiler.Linear
import LinearQFT.Expanders.Family
import LinearQFT.Uniform.Results

/-!
The separate Clifford+T claim immediately after Theorem I.1. The very
same scheduled channel from the adaptive construction is compiled, with
half the requested error reserved for that compilation. The cost on
every physical branch includes initialization, resets and measurements.
-/

noncomputable section
namespace LinearQFT
open Compiler Circuit Filter Polynomial Uniform Factory Scaling

theorem compile_schedule (S : Setup) {d n : ℕ} {ε : ℝ} (h : Accuracy n d ε)
    (hn : 2 ≤ n) (h2 : bits n^2 ≤ n) (h3 : bits n^3 ≤ n)
    (hslots : slots ((factor S d+1)*bits n) (window n)*bits n^2 ≤ n) :
    let F := channel S d n (by omega)
    F.DiamondLE (fourierChannel n) (ε/2) ∧
    ∃ H, Runtime H (fun _ =>
        overhead (gateFactor S d) (coinFactor S d) (factor S d+1) d * n) ∧
      H.DiamondLE F (ε/2) ∧ H.DiamondLE (fourierChannel n) ε := by
  let s := layout d n (by omega)
  have he := scheduled_accuracy S h s
  obtain ⟨H,hH,hh⟩ := Compiler.linear hn h hslots (scheduled_scaling S s h2 h3)
  exact ⟨he,H,hH,hh,(hh.triangle he).mono (by linarith)⟩

theorem clifford_t_regime {ε : ℕ → ℝ} (he : PolynomialRegime ε) :
    ∃ G : ℕ, ∀ᶠ n in atTop, ∃ H : Process (Word n) (Word n),
      Runtime H (fun _ => G*n) ∧ H.TP ∧ H.DiamondLE (fourierChannel n) (ε n) := by
  obtain ⟨d,hd⟩ := he
  obtain ⟨A⟩ := Expanders.lossless
  let S := Setup.ofFamily A
  refine ⟨overhead (gateFactor S d) (coinFactor S d) (factor S d+1) d,?_⟩
  filter_upwards [hd, eventually_ge_atTop 2, bits_pow_eventually 2, bits_pow_eventually 3,
    table_size (factor S d+1)] with n h hn h2 h3 hs
  obtain ⟨_,H,hH,_,hh⟩ := compile_schedule S h hn h2 h3 hs
  exact ⟨H,hH,hH.tp,hh⟩

/-- Gate count only. There is no graph, synthesis or compiler hypothesis. -/
theorem clifford_t_qft (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    ∃ G : ℕ, ∀ᶠ n in atTop, ∃ H : Process (Word n) (Word n),
      Runtime H (fun _ => G*n) ∧ H.TP ∧
      H.DiamondLE (fourierChannel n) (p.eval (n:ℝ))⁻¹ :=
  clifford_t_regime (inverse_polynomial p hd hl)

end LinearQFT
