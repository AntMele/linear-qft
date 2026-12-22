import HexagonV2.Checks.Rate
import UnitaryQFT.Circuit.Plan

/-!
# One coherent comparison

Write the actual preparation in exact Fourier coordinates. On a
Fourier label, the inverse preparation reports the proposed label
and clean work with the same probability as the forward overlap.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem entry_near {U V : Op A B} {d : ℝ} (h : Near U V d) (i : A) (j : B) :
    ‖U j i - V j i‖ ≤ d := by
  have he := h (basis i)
  rw [mul_basis,len_basis,mul_one] at he
  refine le_trans ?_ he
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [len_sq]
  exact single_le_sum (f:=fun a => ‖(U-V) a i‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)

theorem column_total {U : Sq A} (h : IsIso U) (x : A) :
    ∑ y, ‖U y x‖^2 = (1:ℝ) := by
  have he := congrArg (fun X : Sq A => X x x) h.gram
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_one,
    Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.conj_mul',
    Matrix.one_apply,if_true] using he

theorem entry_unit {U : Sq A} (h : IsIso U) (x y : A) :
    ‖U y x‖^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, (single_le_sum (f:=fun a => ‖U a x‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ y)).trans_eq (column_total h x)⟩

def coordinates (F : Sq A) (U : Sq (A × B)) : Sq (A × B) := (onLeft F B)ᴴ * U

theorem coordinates_iso {F : Sq A} {U : Sq (A × B)} (hF : IsIso F) (hU : IsIso U) :
    IsIso (coordinates F U) := (adj_iso (hF.onLeft B)).mul hU

theorem extend_init (F : Sq A) (b : B) :
    onLeft F B * init A b = init A b * F := by
  ext ⟨x,c⟩ y
  rw [mul_init, init_mul]
  simp [onLeft,Matrix.one_apply,mul_ite]

theorem coordinates_near {F : Sq A} {U : Sq (A × B)} {b : B} {d : ℝ}
    (hF : IsIso F) (h : Near (U * init A b) (init A b * F) d) :
    Near (coordinates F U * init A b) (init A b) d := by
  have h' := post (adj_iso (hF.onLeft B)) h
  rw [← extend_init,← Matrix.mul_assoc,← Matrix.mul_assoc (onLeft F B)ᴴ (onLeft F B),
    (hF.onLeft B).gram,Matrix.one_mul] at h'
  exact h'

/-- The probability of reporting y on the actual Fourier label z. -/
def agree (W : Sq (A × B)) (b : B) (z y : A) := ‖W (z,b) (y,b)‖^2

omit [DecidableEq A] in
theorem inverse_agree (F : Sq A) (U : Sq (A × B)) (b : B) (z y : A) :
    ‖(Uᴴ * onLeft F B) (y,b) (z,b)‖^2 = agree (coordinates F U) b z y := by
  rw [show Uᴴ * onLeft F B = (coordinates F U)ᴴ by
    rw [coordinates,conjTranspose_mul,conjTranspose_conjTranspose]]
  simp [agree]

theorem agree_near {W : Sq (A × B)} {b : B} {d : ℝ} (hW : IsIso W)
    (h : Near (W * init A b) (init A b) d) (z y : A) :
    |agree W b z y - (if z = y then 1 else 0)| ≤ 2*d := by
  have he := entry_near h y (z,b)
  rw [mul_init] at he
  have hl := (entry_unit hW (y,b) (z,b)).2
  have hg : ‖W (z,b) (y,b)‖ ≤ 1 := by nlinarith
  unfold agree
  by_cases e : z = y
  · subst z
    simp [init,appendKet] at he
    have hh := norm_sub_norm_le (1:ℂ) (W (y,b) (y,b))
    rw [norm_one,norm_sub_rev] at hh
    rw [if_pos rfl,abs_of_nonpos (sub_nonpos.mpr hl)]
    nlinarith [sq_nonneg (1 - ‖W (y,b) (y,b)‖)]
  · simp [init,appendKet,e] at he
    rw [if_neg e,sub_zero,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (W (z,b) (y,b))]

end HexagonV2.Checks
