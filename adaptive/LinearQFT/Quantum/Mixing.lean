import LinearQFT.Probability.Finite
import LinearQFT.Quantum.Gram

/-! Classical randomization of a quantum operation. The random choice and
the subsequent measurement outcomes are both discarded in the final channel. -/

noncomputable section
namespace LinearQFT
open Matrix Finset
open scoped Classical

variable {A B I : Type} [Fintype I]

def average (P : Law I) (f : I → Sq A) : Sq A :=
  ∑ i, (P.mass i : ℂ) • f i

theorem avg_const (P : Law I) (X : Sq A) : average P (fun _ => X) = X := by
  rw [average, ← sum_smul, ← Complex.ofReal_sum, P.total, Complex.ofReal_one, one_smul]

theorem avg_sub (P : Law I) (f g : I → Sq A) :
    average P (fun i => f i - g i) = average P f - average P g := by
  simp only [average, smul_sub, sum_sub_distrib]

theorem avg_sub_const (P : Law I) (f : I → Sq A) (X : Sq A) :
    average P f - X = average P (fun i => f i - X) := by
  rw [avg_sub P f (fun _ => X), avg_const]

theorem avg_entry (P : Law I) (f : I → Sq A) (a b : A) :
    average P f a b = ∑ i, (P.mass i : ℂ) * f i a b := by
  simp only [average, Matrix.sum_apply, smul_apply, smul_eq_mul]

namespace Process

def mix (P : Law I) (F : I → Process A B) : Process A B :=
  ⟨Σ i, (F i).Outcome, fun ⟨i,j⟩ => (Real.sqrt (P.mass i) : ℂ) • (F i).K j⟩

theorem weight_squared (P : Law I) (i : I) : ‖(Real.sqrt (P.mass i):ℂ)‖^2 = P.mass i := by
  rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (P.nonneg _)]

theorem mix_withRef (P : Law I) (F : I → Process A B) (R : Type) [DecidableEq R] :
    (mix P F).withRef R = mix P (fun i => (F i).withRef R) := by
  unfold mix withRef
  congr 1
  funext ⟨i,j⟩
  ext ⟨y,r⟩ ⟨x,s⟩
  by_cases hh : r = s <;> simp [onLeft_apply, hh]

variable [Fintype A]

theorem mix_act (P : Law I) (F : I → Process A B) (X : Sq A) :
    (mix P F).act X = average P (fun i => (F i).act X) := by
  simp only [mix, act, Fintype.sum_sigma, scalar_evolve, weight_squared,
    average, Finset.smul_sum]

theorem act_average (G : Process A B) (P : Law I) (f : I → Sq A) :
    G.act (average P f) = average P (fun i => G.act (f i)) := by
  simp only [average, act_sum, act_smul]

variable [Fintype B]

theorem TP.mix (P : Law I) {F : I → Process A B} (h : ∀ i, (F i).TP) :
    (Process.mix P F).TP := by
  intro x
  simp only [Process.mix, Fintype.sum_sigma, smul_mulVec, len_smul, mul_pow, weight_squared,
    ← mul_sum, h _ x, ← sum_mul, P.total, one_mul]

end Process

section
variable [Fintype A]

theorem TraceLE.average {P : Law I} {f : I → Sq A} {b : I → ℝ}
    (h : ∀ i, TraceLE (f i) (b i)) : TraceLE (LinearQFT.average P f) (P.expect b) :=
  TraceLE.sum (g := fun i => P.mass i * b i) (fun i _ => (h i).smul (P.nonneg i))

theorem TraceLE.consensus (P : Law I) (f : I → Sq A) (Y : Sq A) (ok : I → Prop)
    (hy : TraceLE Y 1) (hf : ∀ i, TraceLE (f i) 1) (h : ∀ i, ok i → f i = Y) :
    TraceLE (LinearQFT.average P f - Y) (2 * P.prob (fun i => ¬ ok i)) := by
  rw [avg_sub_const]
  let b := fun i => if ¬ok i then (2:ℝ) else 0
  have he : P.expect b = 2 * P.prob (fun i => ¬ok i) := by
    rw [Law.expect, Law.prob, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : ok i <;> simp [b, hi, mul_comm]
  rw [← he]
  refine TraceLE.average (fun i => ?_)
  by_cases hi : ok i
  · simpa only [h i hi, sub_self, b, if_neg (not_not.mpr hi)] using
      (TraceLE.zero (A := A))
  · simpa [b, hi, one_add_one_eq_two] using (hf i).sub hy

theorem TraceLE.normalized {x : Ket A} (h : len x = 1) : TraceLE (pureState x) 1 := by
  simpa only [h, one_pow] using TraceLE.pure x

end

theorem Process.mix_error [Fintype A] [Fintype B] (P : Law I) (F : I → Process A B)
    (G : Process A B) (ok : I → Prop) (hg : G.TP) (hf : ∀ i, (F i).TP)
    (h : ∀ i, ok i → ∀ X, (F i).act X = G.act X) :
    (Process.mix P F).DiamondLE G (2 * P.prob (fun i => ¬ok i)) := by
  intro R _ _ X hx
  rw [mix_withRef, mix_act]
  exact TraceLE.consensus P _ _ ok ((hg.withRef R).contract hx)
    (fun i => ((hf i).withRef R).contract hx) (fun i hi => ext_ref (h i hi) X)

end LinearQFT
