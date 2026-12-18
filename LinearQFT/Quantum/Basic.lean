import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
Coordinate conventions for finite quantum systems. A column is a function from
the basis to ℂ. In particular we never use the supremum norm on this function type.
-/

noncomputable section
namespace LinearQFT

open Matrix Finset
open scoped ComplexConjugate

abbrev Ket (A : Type) := A → ℂ
abbrev Op (A B : Type) := Matrix B A ℂ

variable {A B C R : Type}

def len [Fintype A] (x : Ket A) : ℝ := ‖WithLp.toLp 2 x‖

section
variable [Fintype A] [Fintype B] [Fintype C]

theorem len_nonneg (x : Ket A) : 0 ≤ len x := norm_nonneg _

theorem len_sq (x : Ket A) : len x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)

theorem len_sq_complex (x : Ket A) :
    (len x : ℂ) ^ 2 = star x ⬝ᵥ x := by
  rw [← Complex.ofReal_pow, len_sq, Complex.ofReal_sum]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]

theorem cauchy (x y : Ket A) : ‖star x ⬝ᵥ y‖ ≤ len x * len y := by
  rw [dotProduct_comm]
  exact norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem len_sub_triangle (x y z : Ket A) :
    len (x - z) ≤ len (x - y) + len (y - z) := by
  simp only [len, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem len_smul (c : ℂ) (x : Ket A) : len (c • x) = ‖c‖ * len x :=
  norm_smul c (WithLp.toLp 2 x : EuclideanSpace ℂ A)

theorem len_eq_of_sq {x : Ket A} {y : Ket B} (h : len x ^ 2 = len y ^ 2) :
    len x = len y := by
  nlinarith [len_nonneg x, len_nonneg y]

theorem len_reindex (e : A ≃ B) (x : Ket B) : len (fun i => x (e i)) = len x := by
  apply len_eq_of_sq
  rw [len_sq, len_sq]
  exact e.sum_comp (fun i => ‖x i‖ ^ 2)

/-- A finite-dimensional isometry, without any requirement of surjectivity. -/
def IsIso (U : Op A B) : Prop := ∀ x, len (U *ᵥ x) = len x

/-- Operator norm upper bound, given in pointwise form. -/
def OpLE (U : Op A B) (t : ℝ) : Prop := ∀ x, len (U *ᵥ x) ≤ t * len x

def Near (U V : Op A B) (t : ℝ) : Prop := OpLE (U - V) t

theorem isIso_gram [DecidableEq A] (U : Op A B) (h : Uᴴ * U = 1) : IsIso U := by
  intro x
  apply len_eq_of_sq
  suffices hh : (len (U *ᵥ x) : ℂ) ^ 2 = (len x : ℂ) ^ 2 by exact_mod_cast hh
  rw [len_sq_complex, len_sq_complex, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    h, one_mulVec]

theorem IsIso.mul {U : Op B C} {V : Op A B} (hU : IsIso U) (hV : IsIso V) :
    IsIso (U * V) := by
  intro x
  rw [← mulVec_mulVec, hU, hV]

theorem Near.apply {U V : Op A B} {d : ℝ} (h : Near U V d) (x : Ket A) :
    len (U *ᵥ x - V *ᵥ x) ≤ d * len x := by
  simpa only [sub_mulVec] using h x

theorem near_self (U : Op A B) : Near U U 0 := by
  intro x
  simp [len]

theorem Near.mono {U V : Op A B} {d e : ℝ} (h : Near U V d) (hle : d ≤ e) :
    Near U V e := fun x => (h x).trans (mul_le_mul_of_nonneg_right hle (len_nonneg _))

theorem Near.mul {U U' : Op B C} {V V' : Op A B} {d e : ℝ}
    (hu : Near U U' d) (hv : Near V V' e) (hi : IsIso U') (hj : IsIso V) :
    Near (U * V) (U' * V') (d + e) := by
  intro x
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, add_mul]
  refine (len_sub_triangle _ (U' *ᵥ V *ᵥ x) _).trans (add_le_add ?_ ?_)
  · simpa only [hj x] using hu.apply (V *ᵥ x)
  · rw [← mulVec_sub, hi]
    exact hv.apply x

/-- Apply an operator to the first register and leave the second untouched. -/
def onLeft (U : Op A B) (R : Type) [DecidableEq R] : Op (A × R) (B × R) :=
  Matrix.kronecker U (1 : Matrix R R ℂ)

omit [Fintype A] [Fintype B] in
theorem onLeft_apply [DecidableEq R] (U : Op A B) (i : B) (j : A) (r s : R) :
    onLeft U R (i,r) (j,s) = if r = s then U i j else 0 := by
  simp [onLeft, Matrix.one_apply]

variable [Fintype R] [DecidableEq R]

omit [Fintype B] in
theorem onLeft_mulVec (U : Op A B) (x : Ket (A × R)) (i : B) (r : R) :
    (onLeft U R *ᵥ x) (i,r) = (U *ᵥ (fun j => x (j,r))) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, onLeft_apply]

omit [DecidableEq R] in
theorem len_sq_fibers (x : Ket (A × R)) :
    len x ^ 2 = ∑ r : R, len (fun i => x (i,r)) ^ 2 := by
  simp only [len_sq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem IsIso.onLeft {U : Op A B} (h : IsIso U) (R : Type) [Fintype R] [DecidableEq R] :
    IsIso (LinearQFT.onLeft U R) := by
  intro x
  apply len_eq_of_sq
  rw [len_sq_fibers, len_sq_fibers x]
  simp only [onLeft_mulVec]
  exact sum_congr rfl fun r _ => congrArg (· ^ 2) (h (fun i => x (i,r)))

theorem OpLE.onLeft {U : Op A B} {d : ℝ} (h : OpLE U d) (hd : 0 ≤ d)
    (R : Type) [Fintype R] [DecidableEq R] : OpLE (LinearQFT.onLeft U R) d := by
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hd (len_nonneg _))
  rw [mul_pow, len_sq_fibers, len_sq_fibers x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  simp only [onLeft_mulVec]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (len_nonneg _) (h _) 2

theorem Near.onLeft {U V : Op A B} {d : ℝ} (h : Near U V d) (hd : 0 ≤ d)
    (R : Type) [Fintype R] [DecidableEq R] :
    Near (LinearQFT.onLeft U R) (LinearQFT.onLeft V R) d := by
  have he : LinearQFT.onLeft U R - LinearQFT.onLeft V R =
      LinearQFT.onLeft (U - V) R := by
    ext ⟨i,r⟩ ⟨j,s⟩
    by_cases hs : r = s <;> simp [onLeft_apply, hs]
  unfold Near
  rw [he]
  exact OpLE.onLeft h hd R

end
end LinearQFT
