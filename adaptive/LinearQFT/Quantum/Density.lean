import LinearQFT.Quantum.Wiring
import LinearQFT.Quantum.Statistics
import Mathlib.Analysis.Matrix.Order

/-!
Physical states in matrix form. Factoring a positive matrix gives a
decomposition into unnormalised pure states, with no division by a
possibly vanishing weight.
-/

noncomputable section
namespace LinearQFT
open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] {X : Sq A}

structure Density (X : Sq A) : Prop where
  positive : X.PosSemidef
  trace : X.trace = 1

theorem Density.decompose (h : Density X) :
    ∃ v : A → Ket A, X = ∑ i, pureState (v i) ∧ ∑ i, len (v i)^2 = 1 := by
  classical
  have hp := Matrix.nonneg_iff_posSemidef.mpr h.positive
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  let v : A → Ket A := fun i j => star (U i j)
  have he : X = ∑ i, pureState (v i) := by
    rw [hU]
    ext a b
    simp [Matrix.mul_apply,Matrix.sum_apply,pureState,v,vecMulVec_apply]
  refine ⟨v,he,?_⟩
  have ht := h.trace
  rw [he,trace_sum] at ht
  simp only [trace_pure] at ht
  exact_mod_cast ht

theorem Density.norm (h : Density X) : TraceLE X 1 := by
  obtain ⟨v,he,ht⟩ := h.decompose
  rw [he,← ht]
  exact TraceLE.sum (fun i _ => TraceLE.pure _)

theorem Density.statistics (h : Density X) {F : Process A B} (hf : F.TP) :
    (∀ i, 0 ≤ F.probability X i) ∧ ∑ i, F.probability X i = 1 := by
  obtain ⟨v,he,ht⟩ := h.decompose
  have hc (i : F.Outcome) : F.probability X i = ∑ j, len (F.K i *ᵥ v j)^2 := by
    simp only [Process.probability,he,Matrix.mul_sum,Matrix.sum_mul,pure_evolve,
      trace_sum,pure_trace,Complex.re_sum,Complex.ofReal_re]
  constructor
  · intro i
    rw [hc]
    positivity
  · simp only [hc]
    rw [sum_comm]
    simpa only [hf _] using ht

theorem Density.tensor [DecidableEq A] [DecidableEq B] (h : Density X) (Y : Sq B) (d : ℝ) :
    TraceLE (LinearQFT.tensor Y X) d ↔ TraceLE Y d := by
  constructor
  · intro hx
    have he := (readRight_tp (A := B) (B := A)).contract hx
    rwa [readRight_tensor,h.trace,one_smul] at he
  intro hy
  obtain ⟨v,he,ht⟩ := h.decompose
  let F : Process B (B × A) := ⟨A, fun i => appendKet B (v i)⟩
  have hf : F.TP := by
    intro x
    change ∑ i, len (appendKet B (v i) *ᵥ x)^2 = _
    simp only [append_product,pair_len,mul_pow,← mul_sum,ht,mul_one]
  have ha : F.act Y = LinearQFT.tensor Y X := by
    change (∑ i, appendKet B (v i) * Y * (appendKet B (v i))ᴴ) = _
    rw [he]
    simp only [append_act]
    ext ⟨a,b⟩ ⟨c,e⟩
    simp only [Matrix.sum_apply,tensor_entry,mul_sum]
  rw [← ha]
  exact hf.contract hy

end LinearQFT
