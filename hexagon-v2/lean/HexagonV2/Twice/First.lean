import HexagonV2.Twice.Words

/-!
# The first check

Copy the label into a fresh register, apply the preparation, subtract
the second input, check the intended label and uncompute. The answer
contains the desired phase times a label-dependent probability.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


def prepare (V : Sq (ListWord I s × B)) (x : ListWord I s) :=
  V * onLeft (perm (Equiv.addRight x)) B

theorem prepare_iso {V : Sq (ListWord I s × B)} (hv : IsIso V) (x : ListWord I s) :
    IsIso (prepare V x) := hv.mul ((perm_iso _).onLeft _)

theorem prepare_entry (V : Sq (ListWord I s × B)) (x : ListWord I s) (b : B)
    (u : ListWord I s) : prepare V x (u,b) (0,b) = V (u,b) (x,b) := by
  simp [prepare,Matrix.mul_apply,Fintype.sum_prod_type,onLeft_apply,perm,mul_ite]

def first (T : Test (ListWord I s) W) (b : B) (V : Sq (ListWord I s × B))
    (x y : ListWord I s) :=
  pass T b (prepare V x) (shift y) x

def ready (T : Test (ListWord I s) W) (b : B) : Space (ListWord I s) B W :=
  ((0,b),T.start,false)

def weight (b : B) (V : Sq (ListWord I s × B)) (x : ListWord I s) :=
  agree (coordinates (transform I s) V) b x x

variable {V : Sq (ListWord I s × B)} {T : Test (ListWord I s) W}

theorem weight_mem (b : B) (hv : IsIso V) (x : ListWord I s) :
    weight b V x ∈ Set.Icc (0:ℝ) 1 :=
  entry_unit (coordinates_iso transform_iso hv) _ _

theorem first_iso (ht : T.sound (transform I s) η) (b : B) (hv : IsIso V)
    (x y : ListWord I s) : IsIso (first T b V x y) :=
  pass_iso ht (prepare_iso hv x) (shift_iso y) _ _

theorem first_check (ht : T.sound (transform I s) η) (b : B) (hv : IsIso V)
    (x y : ListWord I s) :
    ‖first T b V x y (ready T b) (ready T b) - wave x y * ↑(weight b V x)‖ ≤ η := by
  have he : amplitudes (transform I s) b (prepare V x) x (0,b) =
      coordinates (transform I s) V (x,b) (x,b) := by
    rw [← amplitudes_coordinate,amplitudes_entry,amplitudes_entry]
    simp_rw [prepare_entry]
  have h := pass_signal transform_iso (shift_iso y) (shift_eigen y) ht b
    (prepare_iso hv x) x (0,b)
  rw [he,wave_symm] at h
  exact h

end HexagonV2.Twice
