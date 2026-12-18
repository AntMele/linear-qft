import LinearQFT.Quantum.Density
import LinearQFT.Quantum.Gram

/-! The finite Kraus semantics gives a linear map preserving trace and positivity, also in the presence of a reference. -/

noncomputable section
namespace LinearQFT.Process
open Matrix
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [Fintype B] {F : Process A B}

/-- The linear map induced by summing the unnormalized branches. -/
def linear (F : Process A B) : Sq A →ₗ[ℂ] Sq B where
  toFun := F.act
  map_add' := F.act_add
  map_smul' := F.act_smul

theorem positive {X : Sq A} (h : X.PosSemidef) : (F.act X).PosSemidef := by
  classical
  exact Matrix.nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg fun i _ => (h.mul_mul_conjTranspose_same (F.K i)).nonneg)

theorem TP.trace (h : F.TP) (X : Sq A) : (F.act X).trace = X.trace := by
  classical
  have hh := F.trace_dual X 1
  simpa only [Process.dual,Matrix.mul_one,Matrix.one_mul,h.gram] using hh

def Channel (F : Process A B) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Sq (A × R)),
    ((F.withRef R).linear X).trace = X.trace ∧
    (X.PosSemidef → ((F.withRef R).linear X).PosSemidef)

theorem TP.channel (h : F.TP) : F.Channel :=
  fun R _ _ X => ⟨(h.withRef R).trace X,fun hx => positive hx⟩

theorem TP.density (h : F.TP) {X : Sq A} (hx : Density X) : Density (F.act X) :=
  ⟨positive hx.positive,(h.trace X).trans hx.trace⟩

private theorem slice_trace {I : Type} [Fintype I] (X : Sq (I × Unit)) :
    X.trace = (slice X () ()).trace := by
  simp [trace,Fintype.sum_prod_type,slice]

theorem Channel.tp (h : F.Channel) : F.TP := by
  intro x
  have ht := (h Unit (onLeft (pureState x) Unit)).1
  change ((F.withRef Unit).act _).trace = _ at ht
  rw [slice_trace,act_slice,slice_unit,slice_trace (onLeft _ _),slice_unit] at ht
  have hh := congrArg Complex.re ht
  simpa only [Process.act,trace_sum,Complex.re_sum,pure_evolve,trace_pure,
    ← Complex.ofReal_pow,Complex.ofReal_re] using hh

theorem channel_iff : F.Channel ↔ F.TP := ⟨Channel.tp, TP.channel⟩

end LinearQFT.Process
