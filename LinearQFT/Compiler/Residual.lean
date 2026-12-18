import LinearQFT.Compiler.Small

/-! Separate the ideal channel into a common part and residual mass on each original outcome. -/

noncomputable section
namespace LinearQFT.Compiler
open Matrix Finset

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  {F G : Process A B} {d : ℝ}

def attenuate (F : Process A B) (w : F.Outcome → ℝ) : Process A B :=
  ⟨F.Outcome,fun i => (Real.sqrt (w i) : ℂ) • F.K i⟩

theorem attenuate_norm (a : ℝ) (ha : 0 ≤ a) : ‖(Real.sqrt a:ℂ)‖^2 = a := by
  rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ha]

theorem attenuate_small {w : F.Outcome → ℝ} (h : F.TP) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, w i ≤ d) : Small (attenuate F w) d := by
  intro x
  rw [← h x,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [attenuate,smul_mulVec,len_smul,mul_pow,attenuate_norm _ (hw _)]
  exact mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)

omit [Fintype B] in
theorem attenuate_act (w : F.Outcome → ℝ) (hw : ∀ i, 0 ≤ w i) (X : Sq A) :
    (attenuate F w).act X = ∑ i, (w i : ℂ) • (F.K i * X * (F.K i)ᴴ) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [attenuate,scalar_evolve,attenuate_norm _ (hw _)]

omit [Fintype B] in
theorem split_act {w : F.Outcome → ℝ} (hw : ∀ i, w i ≤ 1) (X : Sq A) :
    F.act X - (attenuate F (fun i => 1-w i)).act X =
      ∑ i, (w i : ℂ) • (F.K i * X * (F.K i)ᴴ) := by
  rw [attenuate_act _ (fun i => sub_nonneg.mpr (hw i)),Process.act,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp [sub_smul]

omit [Fintype C] in
theorem before_act {U : Op A B} (G : Process B C) (X : Sq A) :
    (Circuit.Program.before U G).act X = G.act (U * X * Uᴴ) := by
  simp only [Circuit.Program.before,Process.act,conjTranspose_mul,Matrix.mul_assoc]

theorem pre_tp {U : Op A B} {G : Process B C} (hu : IsIso U) (hg : G.TP) :
    (Circuit.Program.before U G).TP := by
  intro x
  simp only [Circuit.Program.before,← mulVec_mulVec]
  rw [hg,hu]

end LinearQFT.Compiler
