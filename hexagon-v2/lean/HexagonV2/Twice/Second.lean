import HexagonV2.Twice.Average

/-!
# Why we check twice

The zero block on the two data registers is the desired product
phase times a single real scalar. The first check contributes at most
twice its error and the second check contributes at most its error.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


variable {V : Sq (ListWord I s × B)} {T : Test (ListWord I s) W}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

abbrev Outer (A B W : Type) := Space A (Space A B W) W

def cleanStart (T : Test (ListWord I s) W) (b : B) : Outer (ListWord I s) B W :=
  ((0,ready T b),T.start,false)

def second (T : Test (ListWord I s) W) (b : B) (V : Sq (ListWord I s × B))
    (x y : ListWord I s) :=
  pass T (ready T b) (superpose T b V y) (shift x) y

theorem second_iso (ht : T.sound (transform I s) η) (b : B) (hv : IsIso V)
    (x y : ListWord I s) : IsIso (second T b V x y) :=
  pass_iso ht (superpose_iso ht b hv y) (shift_iso x) _ _

theorem second_check (ht : T.sound (transform I s) η) (b : B) (hv : IsIso V)
    (x y : ListWord I s) :
    let z := cleanStart T b
    ‖second T b V x y z z - wave x y * ↑(avg (weight b V)^2)‖ ≤ 3*η := by
  have he := pass_signal transform_iso (shift_iso x) (shift_eigen x) ht (ready T b)
    (superpose_iso ht b hv y) y (0,ready T b)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he ?_).trans
    (le_of_eq (show η + 2*η = 3*η by ring)))
  rw [← mul_sub,norm_mul,wave_norm,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact average_square ht b hv y

abbrev Pair (I : Type) (s : ℕ) := ListWord I s × ListWord I s

def productPhase (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) : Sq (Pair I s) :=
  diagonal (fun z => wave z.1 z.2)

theorem product_iso : IsIso (productPhase I s) := diagonal_iso (fun _ => wave_norm _ _)

def raw (T : Test (ListWord I s) W) (b : B) (V : Sq (ListWord I s × B)) :=
  select (fun p : Pair I s => second T b V p.1 p.2)

theorem raw_iso (ht : T.sound (transform I s) η) (b : B) (hv : IsIso V) :
    IsIso (raw T b V) := select_iso (fun _ => second_iso ht b hv _ _)

theorem twice_block (ht : T.sound (transform I s) η) (hη : 0 ≤ η) (b : B) (hv : IsIso V) :
    ‖zeroBlock (init (Pair I s) (cleanStart T b)) (raw T b V) -
      (↑(avg (weight b V)^2) : ℂ) • productPhase I s‖ ≤ 3*η := by
  have hr : (↑(avg (weight b V)^2) : ℂ) • productPhase I s =
      diagonal (fun z : Pair I s => wave z.1 z.2 * (↑(avg (weight b V)^2) : ℂ)) := by
    ext x y
    by_cases h : x=y <;> simp [productPhase,diagonal,h,mul_comm]
  rw [hr]
  exact select_norm _ (by positivity) (fun _ => second_check ht b hv _ _)

end HexagonV2.Twice
