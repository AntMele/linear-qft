import Bridge.AsProcess
import Bridge.NativeTests
import Bridge.Dual
import Bridge.Flag
import Bridge.PureTests
import LinearQFT.Quantum.Diamond

/-!
The compiler tests density operators with arbitrary references. We recover
the bound on all matrices in the trace-norm unit ball, with the same error.
-/
namespace LinearQFT.Bridge
open Matrix ConstOverheadCompile.Main

theorem all_tests {n : ℕ} {F G : Process (Word n) (Word n)} {δ : ℝ} (hd : 0 ≤ δ)
    (h : DiamondClose (native F) (native G) δ) : F.DiamondLE G δ := by
  intro R _ _ X hX M hM
  rw [Matrix.mul_sub,trace_sub,Process.trace_dual,Process.trace_dual,← trace_sub,
    ← Matrix.sub_mul]
  suffices hu : OpLE ((F.withRef R).dual M - (G.withRef R).dual M) δ by
    simpa only [mul_one] using hX.test hu hd
  apply dual_estimate hd
  intro x y
  have hz := pure_tests (F := F.withRef (R × Bool)) (G := G.withRef (R × Bool))
    (native_tests h (R × Bool)) (flag x y) _ (offDiag_op hM)
  rw [Matrix.mul_sub,trace_sub,flag_test,flag_test,flag_len] at hz
  rw [sub_mulVec,dotProduct_sub,star_sub,show ∀ a b c d : ℂ, a - b + (c - d) = a + c - (b + d)
    from fun a b c d => by ring]
  exact hz

/-- State the bound using the same real supremum as Theorem I.1. -/
theorem supremum_bound {n : ℕ} {F G : Process (Word n) (Word n)} {δ : ℝ}
    (h : F.DiamondLE G δ) : F.diamond G ≤ δ := by
  apply csSup_le (Process.tests_nonempty _ _)
  rintro _ ⟨R,f,r,X,hx,rfl⟩
  exact diamond_iff F G δ |>.mp h R X hx

end LinearQFT.Bridge
