import LinearQFT.Compiler.Residual

/-! Separate the failed histories and trace out the bank after the last operation. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Refinement

variable (a : Refinement S F) (s : S.Profile)

def retained (i : F.Outcome) := ∑ j, a.mass i j

def prepared := Program.before (appendKet A (S.state s)) a.process

def failure : Process A (B × S.W) := by
  classical
  exact ⟨a.process.Outcome,fun x => if a.coeff x.1 x.2 = 0 then (a.prepared s).K x else 0⟩

def output := (a.prepared s).seq (readRight B S.W)
def failed := (a.failure s).seq (readRight B S.W)

theorem success (X : Sq A) {t : ℕ} (ha : Valid a s t g r)
    (i : F.Outcome) (j : a.J i) :
    let V := (a.prepared s).K ⟨i,j⟩
    let W := (a.failure s).K ⟨i,j⟩
    (readRight B S.W).act (V * X * Vᴴ - W * X * Wᴴ) =
      (a.mass i j : ℂ) • (F.K i * X * (F.K i)ᴴ) := by
  classical
  dsimp only [failure]
  by_cases hj : a.coeff i j = 0
  · simp [hj,mass,Process.act]
  rw [if_neg hj,Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  have hv : (a.prepared s).K ⟨i,j⟩ = a.coeff i j •
      (appendKet B (S.state (a.next i j)) * F.K i) := ha.exact _ _ hj
  rw [hv,scalar_evolve,Process.act_smul,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (F.K i) X,← Matrix.mul_assoc (F.K i * X),← Matrix.mul_assoc (appendKet _ _) _ (appendKet _ _)ᴴ,
    append_act,discard_right _ (S.unit _)]
  rfl

theorem common (X : Sq A) {t : ℕ} (ha : Valid a s t g r) :
    (a.output s).act X - (a.failed s).act X =
      ∑ i, (a.retained i : ℂ) • (F.K i * X * (F.K i)ᴴ) := by
  rw [output,failed,Process.seq_act,Process.seq_act,← Process.act_sub]
  change (readRight B S.W).act
    ((∑ x : Σ i, a.J i, (a.prepared s).K x * X * ((a.prepared s).K x)ᴴ) -
      ∑ x : Σ i, a.J i, (a.failure s).K x * X * ((a.failure s).K x)ᴴ) = _
  rw [← sum_sub_distrib]
  change (readRight B S.W).act
    (∑ x : Σ i, a.J i, ((a.prepared s).K x * X * ((a.prepared s).K x)ᴴ -
      (a.failure s).K x * X * ((a.failure s).K x)ᴴ)) = _
  rw [Fintype.sum_sigma,Process.act_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Process.act_sum,retained,Complex.ofReal_sum,Finset.sum_smul]
  exact sum_congr rfl fun j _ => a.success s X ha i j

end Refinement

end LinearQFT.Compiler
