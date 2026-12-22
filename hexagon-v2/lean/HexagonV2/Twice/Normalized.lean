import HexagonV2.Twice.Magnitude
import HexagonV2.Correction.Normalize

/-!
# The normalized product phase

Use a dyadic threshold determined only by the single-word circuit and
the number of words. One amplification step is enough.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Correction

abbrev BatchSpace (I : Type) (s : ℕ) (B W : Type) :=
  Pair I s × Outer (ListWord I s) (I → B) W

def batchInit (T : Test (ListWord I s) W) (b : B) :=
  init (Pair I s) (cleanStart T (fun _ : I => b))

def batchRaw (T : Test (ListWord I s) W) (b : B) (U : Sq (Word s × B)) :=
  raw T (fun _ : I => b) (copies I U)

def phaseUnit (T : Test (ListWord I s) W) (b : B) (U : Sq (Word s × B)) (p : ℕ) :=
  normalizedCircuit (batchInit T b) (batchRaw T b U) p
    (acceptance p (meanProb b U ^ (2*Fintype.card I)))

variable {T : Test (ListWord I s) W} {U : Sq (Word s × B)} {b : B} {d : ℝ} {p : ℕ}

theorem phase_iso (ht : T.sound (transform I s) η) (hu : IsIso U) (b : B) (p : ℕ) :
    IsIso (phaseUnit T b U p) :=
  normalized_iso (init_iso _) (raw_iso ht _ (copies_iso hu)) _ _

theorem phase_accuracy (ht : T.sound (transform I s) η) (hη : 0 ≤ η) (hu : IsIso U)
    (hd : Near (U * init _ b) (init _ b * qft s) d) (hm : 8*(Fintype.card I:ℝ)*d ≤ 1)
    (he : 3*η ≤ 1/(2:ℝ)^p) :
    let K := withPhaseRegister (batchInit T b) (2^(p+1))
    ‖phaseUnit T b U p * K - K * productPhase I s‖^2 ≤ 40/(2:ℝ)^p :=
  normalized_joint (init_iso _) (raw_iso ht _ (copies_iso hu)) product_iso
    (batch_lower hu hd hm) ((batch_scalar ht hη b hu).trans he)

end HexagonV2.Twice
