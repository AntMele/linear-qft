import LinearQFT.Compiler.Simulation
import LinearQFT.Quantum.Wiring

/-! Control the diamond norm of a set of histories by its largest probability on any pure input. -/

noncomputable section
namespace LinearQFT.Compiler
open Matrix Finset

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  {F G : Process A B} {d : ℝ}

def Small (F : Process A B) (d : ℝ) :=
  ∀ x, ∑ i, len (F.K i *ᵥ x)^2 ≤ d * len x^2

namespace Small

theorem ref (h : Small F d) (R : Type) [Fintype R] [DecidableEq R] :
    Small (F.withRef R) d := by
  intro x
  change (∑ i, len (onLeft (F.K i) R *ᵥ x) ^ 2) ≤ _
  simp only [len_sq_fibers,onLeft_mulVec]
  rw [sum_comm,mul_sum]
  exact sum_le_sum (fun r _ => h (fun i => x (i,r)))

theorem dual (h : Small F d) (hd : 0 ≤ d) {M : Sq B} (hm : OpLE M 1) :
    OpLE (F.dual M) d := by
  apply opLE_of_pair _ hd
  intro x y
  simp only [Process.dual,sum_mulVec,dotProduct_sum,← mulVec_mulVec]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, len (F.K i *ᵥ x) * len (F.K i *ᵥ y) := by
      refine sum_le_sum fun i _ => ?_
      rw [dotProduct_mulVec,← star_mulVec]
      simpa only [one_mul] using hm.pair (F.K i *ᵥ x) (F.K i *ᵥ y)
    _ ≤ _ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => len (F.K i *ᵥ x))
        (fun i => len (F.K i *ᵥ y))).trans ?_
      refine (mul_le_mul (Real.sqrt_le_sqrt (h x)) (Real.sqrt_le_sqrt (h y))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_mul hd,Real.sqrt_mul hd,Real.sqrt_sq (len_nonneg _),
        Real.sqrt_sq (len_nonneg _),mul_mul_mul_comm,Real.mul_self_sqrt hd]
      ring

theorem norm (h : Small F d) (hd : 0 ≤ d) {X : Sq A} (hx : TraceLE X 1) :
    TraceLE (F.act X) d := by
  intro M hm
  rw [Process.trace_dual]
  simpa only [mul_one] using hx.test (h.dual hd hm) hd

end Small

theorem weight_trace (F : Process A B) (x : Ket A) :
    (F.act (pureState x)).trace = ((∑ i, len (F.K i *ᵥ x)^2:ℝ):ℂ) := by
  simp [Process.act,trace_sum,pure_evolve,trace_pure]

theorem same_failure (hf : F.TP) (hg : G.TP) {J L : Process A B}
    (eq : ∀ X, F.act X - G.act X = J.act X - L.act X) (hl : Small L d) : Small J d := by
  intro x
  have he := congrArg Matrix.trace (eq (pureState x))
  rw [trace_sub,trace_sub,weight_trace,weight_trace,weight_trace,weight_trace,hf,hg,sub_self] at he
  rw [Complex.ofReal_injective (sub_eq_zero.mp he.symm)]
  exact hl x

theorem close (hf : F.TP) (hg : G.TP) {J L : Process A B}
    (eq : ∀ X, F.act X - G.act X = J.act X - L.act X) (hl : Small L d) (hd : 0 ≤ d) :
    F.DiamondLE G (2*d) := by
  have hj := same_failure hf hg eq hl
  intro R _ _ X hx
  have he : (F.withRef R).act X - (G.withRef R).act X =
      (J.withRef R).act X - (L.withRef R).act X := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have H := congrFun (congrFun (eq (slice X r s)) i) j
    simp only [Matrix.sub_apply] at H ⊢
    rw [← Process.act_slice,← Process.act_slice,← Process.act_slice,← Process.act_slice] at H
    exact H
  rw [he,two_mul]
  exact ((hj.ref R).norm hd hx).sub ((hl.ref R).norm hd hx)

end LinearQFT.Compiler
