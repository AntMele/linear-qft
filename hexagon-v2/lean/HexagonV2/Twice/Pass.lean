import HexagonV2.Twice.Label

/-!
# One prepare, subtract, check and unprepare pass

We first calculate its exact zero block. Only one factor is inexact,
the zero block of the check. The surrounding unitary operations do not
increase the error.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

abbrev Space (A B W : Type) := (A × B) × W × Bool

def pass (T : Test A W) (b : B) (V : Sq (A × B)) (S : Sq A) (y : A) :
    Sq (Space A B W) :=
  onLeft Vᴴ (W × Bool) * clean (T.unitary y) b * onLeft (onLeft S B * V) (W × Bool)

theorem pass_iso {F : Sq A} {T : Test A W} {V : Sq (A × B)} {S : Sq A}
    (h : T.sound F η) (hv : IsIso V) (hs : IsIso S) (b : B) (y : A) :
    IsIso (pass T b V S y) :=
  (((adj_iso hv).onLeft _).mul (clean_iso (h y).1 _)).mul (((hs.onLeft _).mul hv).onLeft _)

theorem init_onLeft (V : Sq A) (w : W) :
    (init A w)ᴴ * onLeft Vᴴ W = Vᴴ * (init A w)ᴴ := by
  have he := congrArg (fun U : Op A (A × W) => Uᴴ) (extend_init V w)
  dsimp only at he
  rw [conjTranspose_mul,conjTranspose_mul] at he
  rw [show (onLeft V W)ᴴ = onLeft Vᴴ W by
    ext ⟨x,c⟩ ⟨y,d⟩
    by_cases h : d=c
    · simp [onLeft_apply,h]
    · simp [onLeft_apply,h,Ne.symm h]] at he
  exact he

theorem pass_block (T : Test A W) (b : B) (V : Sq (A × B)) (S : Sq A) (y : A) :
    zeroBlock (init (A × B) (T.start,false)) (pass T b V S y) =
      Vᴴ * zeroBlock (init (A × B) (T.start,false)) (clean (T.unitary y) b) *
        (onLeft S B * V) := by
  simp only [zeroBlock,pass,Matrix.mul_assoc]
  rw [extend_init]
  simp only [← Matrix.mul_assoc]
  rw [init_onLeft]

def idealPass (F : Sq A) (b : B) (V : Sq (A × B)) (S : Sq A) (y : A) : Sq (A × B) :=
  Vᴴ * (init A b * projector F y * (init A b)ᴴ) * (onLeft S B * V)

theorem pass_bound {F : Sq A} {T : Test A W} {V : Sq (A × B)} {S : Sq A}
    (h : T.sound F η) (hv : IsIso V) (hs : IsIso S) (b : B) (y : A) :
    ‖zeroBlock (init (A × B) (T.start,false)) (pass T b V S y) -
      idealPass F b V S y‖ ≤ η := by
  rw [pass_block,idealPass,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (iso_op_le ((hs.onLeft B).mul hv))).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (iso_op_le (adj_iso hv))).trans (clean_bound h b y))))

theorem pass_entry {F : Sq A} {T : Test A W} {V : Sq (A × B)} {S : Sq A}
    (h : T.sound F η) (hv : IsIso V) (hs : IsIso S) (b : B) (y : A) (i : A × B) :
    let z := (i,T.start,false)
    ‖pass T b V S y z z - idealPass F b V S y i i‖ ≤ η := by
  have hb := pass_bound h hv hs b y
  have he := entry_near ((operator_error_iff _ _ ((norm_nonneg _).trans hb)).mpr hb) i i
  rw [Taylor.init_entry] at he
  exact he

end HexagonV2.Twice
