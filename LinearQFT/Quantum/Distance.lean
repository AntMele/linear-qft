import LinearQFT.Quantum.Basic

/-!
The trace norm is specified by duality with the operator unit ball. The diamond
bound tests **all** matrices on the joint input and all finite references, not
just diagonal states or product inputs. There is no factor 1/2 in either bound.
-/

noncomputable section
namespace LinearQFT
open Matrix Finset
open scoped ComplexConjugate Matrix

abbrev Sq (A : Type) := Op A A
def pureState {A : Type} (x : Ket A) : Sq A := vecMulVec x (star x)

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem trace_pure (x : Ket A) : (pureState x).trace = (len x : ℂ)^2 := by
  rw [pureState, trace_vecMulVec, dotProduct_comm, len_sq_complex]

omit [Fintype B] in
theorem pure_evolve (U : Op A B) (x : Ket A) :
    U * pureState x * Uᴴ = pureState (U *ᵥ x) := by
  simp only [pureState, mul_vecMulVec, vecMulVec_mul, star_mulVec]

theorem OpLE.pair {U : Op A B} {d : ℝ} (h : OpLE U d) (x : Ket B) (y : Ket A) :
    ‖star x ⬝ᵥ (U *ᵥ y)‖ ≤ len x * (d * len y) :=
  (cauchy _ _).trans (mul_le_mul_of_nonneg_left (h y) (len_nonneg _))

theorem opLE_of_pair {U : Op A B} {d : ℝ}
    (h : ∀ x y, ‖star x ⬝ᵥ (U *ᵥ y)‖ ≤ len x * (d * len y)) (hd : 0 ≤ d) :
    OpLE U d := by
  intro y
  by_cases hz : len (U *ᵥ y) = 0
  · rw [hz]
    exact mul_nonneg hd (len_nonneg _)
  have he := h (U *ᵥ y) y
  rw [← len_sq_complex, norm_pow, Complex.norm_of_nonneg (len_nonneg _), sq] at he
  exact le_of_mul_le_mul_left he (lt_of_le_of_ne (len_nonneg _) (Ne.symm hz))

theorem OpLE.mul {U : Op B C} {V : Op A B} {d e : ℝ} (hu : OpLE U d)
    (hv : OpLE V e) (hd : 0 ≤ d) : OpLE (U * V) (d * e) := by
  intro x
  rw [← mulVec_mulVec, mul_assoc]
  exact (hu _).trans (mul_le_mul_of_nonneg_left (hv x) hd)

theorem OpLE.adjoint {U : Op A B} {d : ℝ} (hu : OpLE U d) (hd : 0 ≤ d) :
    OpLE Uᴴ d := by
  apply opLE_of_pair _ hd
  intro x y
  rw [dotProduct_mulVec, ← star_mulVec]
  exact (cauchy _ _).trans <| by
    simpa only [mul_assoc, mul_left_comm d] using
      (mul_le_mul_of_nonneg_right (hu x) (len_nonneg y))

theorem IsIso.op {U : Op A B} (h : IsIso U) : OpLE U 1 := by
  intro x
  rw [h, one_mul]

/-- Dual definition of a bound on the Schatten 1-norm. -/
def TraceLE (X : Sq A) (d : ℝ) : Prop :=
  ∀ M : Sq A, OpLE M 1 → ‖(M * X).trace‖ ≤ d

namespace TraceLE

variable {X Y Z : Sq A} {d e : ℝ}

theorem mono (h : TraceLE X d) (he : d ≤ e) : TraceLE X e :=
  fun M hM => (h M hM).trans he

theorem zero : TraceLE (0 : Sq A) 0 := by
  intro M _
  simp

theorem add (h : TraceLE X d) (g : TraceLE Y e) : TraceLE (X + Y) (d + e) := by
  intro M hM
  rw [Matrix.mul_add, trace_add]
  exact (norm_add_le _ _).trans (add_le_add (h M hM) (g M hM))

theorem triangle (h : TraceLE (X - Y) d) (g : TraceLE (Y - Z) e) :
    TraceLE (X - Z) (d + e) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem sub (h : TraceLE X d) (g : TraceLE Y e) : TraceLE (X - Y) (d + e) := by
  intro M hM
  rw [Matrix.mul_sub, trace_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h M hM) (g M hM))

theorem smul (h : TraceLE X d) {w : ℝ} (hw : 0 ≤ w) :
    TraceLE ((w : ℂ) • X) (w * d) := by
  intro M hM
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, norm_mul, Complex.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h M hM) hw

theorem sum {ι : Type} {s : Finset ι} {f : ι → Sq A} {g : ι → ℝ}
    (h : ∀ i ∈ s, TraceLE (f i) (g i)) : TraceLE (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro M hM
  rw [Matrix.mul_sum, trace_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => h i hi M hM)

theorem pure (x : Ket A) : TraceLE (pureState x) (len x ^ 2) := by
  intro M hM
  rw [pureState, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, sq]
  simpa only [one_mul] using hM.pair x x

theorem test (h : TraceLE X d) {M : Sq A} (hM : OpLE M e) (he : 0 ≤ e) :
    ‖(M * X).trace‖ ≤ e * d := by
  by_cases hz : e = 0
  · subst e
    have hm : M = 0 := by
      classical
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [zero_mulVec]
      have hzero := hM (Pi.single i (1 : ℂ))
      rw [zero_mul] at hzero
      exact WithLp.toLp_injective 2 (by
        rw [WithLp.toLp_zero]
        exact norm_eq_zero.mp (le_antisymm hzero (len_nonneg _)))
    rw [hm, Matrix.zero_mul, trace_zero, norm_zero, zero_mul]
  have hp := lt_of_le_of_ne he (Ne.symm hz)
  have g : OpLE ((e : ℂ)⁻¹ • M) 1 := by
    intro x
    rw [smul_mulVec, len_smul, norm_inv, Complex.norm_of_nonneg he, one_mul]
    exact (inv_mul_le_iff₀ hp).mpr (hM x)
  have k := h _ g
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg he] at k
  exact (inv_mul_le_iff₀ hp).mp k

theorem sandwich {U V : Op A B} {u v : ℝ} (h : TraceLE X d)
    (hu : OpLE U u) (hv : OpLE V v) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) :
    TraceLE (U * X * Vᴴ) (v * (1 * u) * d) := by
  intro M hM
  rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc M, ← Matrix.mul_assoc]
  exact h.test ((hv.adjoint hv0).mul (hM.mul hu zero_le_one) hv0)
    (mul_nonneg hv0 (mul_nonneg zero_le_one hu0))

theorem between {U V : Op A B} (h : TraceLE X 1)
    (hu : IsIso U) (hv : IsIso V) (he : Near U V e) (he0 : 0 ≤ e) :
    TraceLE (U * X * Uᴴ - V * X * Vᴴ) (2 * e) := by
  have H := (h.sandwich he hu.op he0 zero_le_one).add
    (h.sandwich hv.op he zero_le_one he0)
  rw [Matrix.sub_mul, Matrix.sub_mul, conjTranspose_sub, Matrix.mul_sub,
    sub_add_sub_cancel] at H
  simpa [two_mul] using H

end TraceLE
end LinearQFT
