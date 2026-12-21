import Theorems.hex_94.hex_62.Thm_ConstOverheadCompile_Main_theorem_1

/-!
Section V uses a gate budget G = g*n and reserves half of the error for
compilation. The width w of the input circuit may include workspace.
-/

namespace LinearQFT.Prove2Me
open ConstOverheadCompile.Main

/-- Apply Zhang et al., Theorem 1, with K = 2 and a fixed positive exponent d.
The overhead is uniform in the circuit, its width and the input size. -/
theorem compile_linear (g d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, ∀ (n w : ℕ), 1 ≤ g*n →
      ∀ A : AdaptiveCircuit ArbGates w, A.maxGates ≤ g*n →
        ∃ (a : ℕ) (B : AdaptiveCircuit CliffordT (w + a)),
          (B.maxGates : ℝ) ≤ C*n ∧
          DiamondClose B.dataChannelRef A.channelRef (1 / (2 * ((g*n : ℕ) : ℝ)^d)) := by
  obtain ⟨C,h⟩ := theorem_1 2 (d : ℝ) (by norm_num) (by exact_mod_cast hd)
  refine ⟨C*g, ?_⟩
  intro n w hn A hA
  obtain ⟨a,B,hg,he⟩ := h w (g*n) hn A hA
  refine ⟨a,B,?_,?_⟩
  · simpa only [Nat.cast_mul, mul_assoc] using hg
  · simpa only [Real.rpow_natCast] using he

end LinearQFT.Prove2Me
