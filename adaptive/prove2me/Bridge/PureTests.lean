import Bridge.Output

noncomputable section
namespace LinearQFT.Bridge
open Matrix
open scoped ComplexOrder

/-- A pure input of arbitrary length contributes its squared length times the
error bound for normalized states. -/
theorem pure_tests {A : Type} [Fintype A] {F G : Process A A} {δ : ℝ}
    (h : ∀ X : Sq A, Density X → TraceLE (F.act X - G.act X) δ) (z : Ket A) :
    TraceLE (F.act (pureState z) - G.act (pureState z)) (δ * len z ^ 2) := by
  by_cases hz : len z = 0
  · have he : z = 0 := WithLp.toLp_injective 2 (by
      rw [WithLp.toLp_zero]
      exact norm_eq_zero.mp hz)
    rw [hz, he]
    simpa [pureState, Process.act] using (TraceLE.zero (A := A))
  let y := (len z : ℂ)⁻¹ • z
  have hy : len y = 1 := by
    unfold y
    rw [len_smul, norm_inv, Complex.norm_of_nonneg (len_nonneg z)]
    exact inv_mul_cancel₀ hz
  have hd : Density (pureState y) :=
    ⟨posSemidef_vecMulVec_self_star y, by rw [trace_pure, hy]; simp⟩
  have he : pureState z = ((len z ^ 2 : ℝ) : ℂ) • pureState y := by
    have hc : (len z : ℂ) ≠ 0 := by exact_mod_cast hz
    rw [← Complex.norm_of_nonneg (len_nonneg z), ← pure_smul]
    simp [y, smul_smul, hc]
  rw [he, F.act_smul, G.act_smul, ← smul_sub, mul_comm]
  exact (h _ hd).smul (sq_nonneg _)

end LinearQFT.Bridge
