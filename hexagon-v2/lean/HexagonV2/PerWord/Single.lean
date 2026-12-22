import HexagonV2.PerWord.Cubic

/-!
# Exact zero block with a rounded threshold
-/

noncomputable section
namespace HexagonV2.PerWord
open HexagonV2.Twice HexagonV2.Checks HexagonV2.Correction HexagonV2.Erase
open HexagonV2.Simulation LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η z : ℝ}
variable {I : Type} [Fintype I] [DecidableEq I] {s p r q : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def one (U : Sq (A × B)) (b : B) (p : ℕ) (z : ℝ) :=
  ordinary (p+1) (normalizedCircuit (init A b) U p (acceptance p z))

theorem one_iso {U : Sq (A × B)} (hu : IsIso U) (b : B) (p : ℕ) (z : ℝ) :
    IsIso (one U b p z) :=
  ordinary_iso (normalized_iso (init_iso _) hu _ _)

theorem coin_block (W : Sq ((A × B) × Fin (2^p))) (b : B) :
    zeroBlock (init A (b,(0:Word p))) (ordinary p W) =
    zeroBlock (withPhaseRegister (init A b) (2^p)) W := by
  rw [← loadCoin_init b p]
  simp only [zeroBlock,ordinary,conjTranspose_mul,Matrix.mul_assoc]

theorem one_block {U : Sq (A × B)} {F : Sq A} {b : B} (hu : IsIso U) (hF : IsIso F)
    (hz : z ∈ Set.Icc (1/2:ℝ) 1) (he : zeroBlock (init A b) U = (z:ℂ) • F) (p : ℕ) :
    zeroBlock (init A (b,(0:Word (p+1)))) (one U b p z) = (gamma p z:ℂ) • F := by
  have hc := (rounding p hz).1
  have hw : IsIso (applyPhase U (signs p (acceptance p z))) := applyPhase_iso hu (fourPhase_unit _ _ _)
  rw [one,coin_block,normalizedCircuit,amplify_cubic
    (withPhaseRegister_iso (init_iso b) (by positivity)) hw,
    phase_block,mean_signs hc,he,smul_smul (fraction p (acceptance p z):ℂ) (z:ℂ) F,← Complex.ofReal_mul]
  exact cubic_exact hF _

def reading (U : Sq (ListWord I s × B)) (b : B) (p : ℕ) :=
  one (eraseUnit U) (eraseStart I s b) p (avg (hit U b))

theorem reading_block {U : Sq (ListWord I s × B)} (hu : IsIso U) (b : B)
    (hz : avg (hit U b) ∈ Set.Icc (1/2:ℝ) 1) (p : ℕ) :
    zeroBlock (init (ListWord I s) (eraseStart I s b,(0:Word (p+1)))) (reading U b p) =
      (gamma p (avg (hit U b)):ℂ) • transform I s :=
  one_block (erase_iso hu) transform_iso hz (shifted_block U b) p

end HexagonV2.PerWord
