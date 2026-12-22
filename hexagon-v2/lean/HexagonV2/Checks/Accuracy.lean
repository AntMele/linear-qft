import HexagonV2.Checks.Behavior

/-!
# A uniform operator bound for the complete check

The check is diagonal in the Fourier basis. Thus one bound valid on
every label controls the joint operator norm, including superpositions
of different data labels.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

open scoped Matrix.Norms.L2Operator

variable {B : Type} [DecidableEq B] [Fintype B] [DecidableEq I] [DecidableEq J]

def projector (F : Sq I) (y : I) := F * diagonal (basis y) * Fᴴ

def Accurate (E : Matrix J I ℤ) (t : ℕ) (b : B) (U : Sq (Word s × B)) (η : ℝ) :=
  ∀ x y : ListWord I s, |threshold t (chances E b U x y) - (if x=y then 1 else 0)| ≤ η

theorem restore_basis {F V : Sq I} (h : IsIso F) {D : Sq I} (he : Fᴴ * V * F = D) :
    V = F * D * Fᴴ := by
  rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp h.gram,
    Matrix.one_mul, Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp h.gram,Matrix.mul_one]

theorem check_form (E : Matrix J I ℤ) (t : ℕ) (b : B) {U : Sq (Word s × B)}
    (hu : IsIso U) (y : ListWord I s) :
    zeroBlock (checkInit I J s b) (check E t b U y) =
      transform I s * diagonal (fun x => (threshold t (chances E b U x y) : ℂ)) *
        (transform I s)ᴴ :=
  restore_basis transform_iso (diagonal_check E t b hu y)

theorem check_norm {E : Matrix J I ℤ} {b : B} {U : Sq (Word s × B)}
    {η : ℝ} (hu : IsIso U) (hη : 0 ≤ η) (h : Accurate E t b U η) (y : ListWord I s) :
    ‖zeroBlock (checkInit I J s b) (check E t b U y) - projector (transform I s) y‖ ≤ η := by
  rw [check_form E t b hu,projector]
  refine (operator_error_iff _ _ hη).mp
    (pre (adj_iso transform_iso) (post transform_iso (diagonal_near hη ?_)))
  intro x
  have he : basis y x = ((if x=y then (1:ℝ) else 0) : ℝ) := by
    by_cases hxy : x=y <;> simp [hxy]
  rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h x y

theorem check_family :
    ∃ C : ℕ, 0 < C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (E : Matrix J I ℤ) (t : ℕ),
      Fintype.card J ≤ C * Fintype.card I ∧
      Batch.Both E (C * Fintype.card I) ∧
      ∀ (s ℓ : ℕ), C ≤ ℓ → ∀ (B : Type) [Fintype B] [DecidableEq B]
      (b : B) (U : Sq (Word s × B)), IsIso U →
      Near (U * init _ b) (init _ b * qft s) (1/2^ℓ/2) →
      let η := 1 / (2:ℝ)^(ℓ*Fintype.card I / C)
      Accurate E t b U η ∧ ∀ y, IsIso (check E t b U y) ∧
        ‖zeroBlock (checkInit I J s b) (check E t b U y) - projector (transform I s) y‖ ≤ η := by
  obtain ⟨C,hC,h⟩ := exponential_checks
  refine ⟨C,hC,?_⟩
  intro I _ _ _
  obtain ⟨J,f,d,E,t,hn,hb,hr⟩ := h I
  refine ⟨J,f,d,E,t,hn,hb,?_⟩
  intro s ℓ hl B _ _ b U hu hd η
  have ha : Accurate E t b U η := by
    intro x y
    apply hr s ℓ hl x y _ (chances_mem E b hu x y)
    intro j c hc
    exact (chances_wrong E b hu hd x y j c hc).trans_eq (by ring)
  exact ⟨ha,fun y => ⟨check_iso E b hu y,check_norm hu (by unfold η; positivity) ha y⟩⟩

end HexagonV2.Checks
