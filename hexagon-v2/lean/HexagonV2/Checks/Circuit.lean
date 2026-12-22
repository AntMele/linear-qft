import HexagonV2.Checks.Flags
import HexagonV2.Checks.Transcript
import UnitaryQFT.Shifts.Uniform

/-!
# The full unitary check

Initialize the probes and one flag, apply Hadamards, the shared
subtraction and the inverse preparations, record disagreements above
threshold, then undo the computation.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

open UnitaryQFT.Shifts

variable {B : Type} [DecidableEq B] [Fintype B] [DecidableEq I] [DecidableEq J]

abbrev Arena (I J : Type) (s : ℕ) (B : Type) := ListWord I s × Probes J s B

def beforeFlag (E : Matrix J I ℤ) (U : Sq (Word s × B)) : Sq (Arena I J s B) :=
  onRight _ (LinearQFT.parallel (fun _ : J => Uᴴ)) *
    (perm (kick E s B) *
      onRight _ (LinearQFT.parallel (fun _ : J => onLeft (wordHadamards s) B)))

def setup (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (s : ℕ) (b : B) :=
  init (ListWord I s) (fun _ : J => ((0 : Word s),b))

def accept (t : ℕ) (a : ListWord J s) (b : B) (v : Probes J s B) : Bool :=
  decide (count (reports (fun j => (a j,b)) v) ≤ t)

def check (E : Matrix J I ℤ) (t : ℕ) (b : B) (U : Sq (Word s × B)) (y : ListWord I s) :=
  flagged (fun v => accept t (encode E y) b v.2) (beforeFlag E U)

theorem check_iso (E : Matrix J I ℤ) (b : B) {U : Sq (Word s × B)} (hu : IsIso U)
    (y : ListWord I s) : IsIso (check E t b U y) := by
  apply flagged_iso
  exact ((LinearQFT.parallel_iso (fun _ : J => adj_iso hu)).onRight _).mul
    ((perm_iso _).mul ((LinearQFT.parallel_iso (fun _ : J =>
      (wordHadamards_gates s).iso.onLeft B)).onRight _))

theorem prepare_probes (b : B) :
    onRight (ListWord I s) (LinearQFT.parallel (fun _ : J => onLeft (wordHadamards s) B)) *
      setup I J s b =
      appendKet (ListWord I s) (bundle (fun _ : J => testState (s:=s) b 0)) := by
  have he (v : Word s × B) : onLeft (wordHadamards s) B v (0,b) = testState b 0 v := by
    have hh := congrFun (wordHadamards_apply s) v.1
    rw [mul_basis] at hh
    simp [onLeft,Matrix.one_apply,testState,hh,qft_apply,plus]
  ext ⟨x,v⟩ y
  rw [setup,mul_init,onRight_apply]
  simp [LinearQFT.parallel,he,appendKet,bundle]

theorem forward (E : Matrix J I ℤ) (b : B) (U : Sq (Word s × B)) :
    beforeFlag E U * setup I J s b = compareAll E b U := by
  rw [beforeFlag,Matrix.mul_assoc,Matrix.mul_assoc,prepare_probes]
  rfl

def checkInit (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : ℕ) (b : B) :=
  init (Arena I J s B) false * setup I J s b

theorem checkInit_iso (b : B) : IsIso (checkInit I J s b) :=
  (init_iso _).mul (init_iso _)

theorem compressed (E : Matrix J I ℤ) (b : B) (U : Sq (Word s × B)) (y : ListWord I s) :
    zeroBlock (checkInit I J s b) (check E t b U y) =
      filterBlock (fun v => accept t (encode E y) b v.2) (compareAll E b U) := by
  rw [checkInit,check,flagged_block,forward]

end HexagonV2.Checks
