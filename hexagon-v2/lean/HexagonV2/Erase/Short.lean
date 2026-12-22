import HexagonV2.Erase.Replace
import HexagonV2.Twice.Phase

/-!
# Normalization of the short transforms

For a high-accuracy word reader the average success probability on
the entire list is already at least one half. We can therefore skip
the optional amplification on individual words and normalize once.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


open HexagonV2.Simulation HexagonV2.Correction

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

abbrev Workspace (I : Type) (s : ℕ) (B W : Type) (r : ℕ) :=
  (Aux I s B × W) × Word (2*r+6+1)

def start (I : Type) (s : ℕ) (b : B) (w : W) (r : ℕ) : Workspace I s B W r :=
  ((eraseStart I s b,w),0)

def boost (U : Sq (Pair I s × W)) (V : Sq (ListWord I s × B)) (b : B) (w : W) (r : ℕ) :=
  normalizedCircuit (init (ListWord I s) (eraseStart I s b,w)) (regroup (runBoth V U))
    (2*r+6) (acceptance (2*r+6) (avg (hit V b)))

def short (U : Sq (Pair I s × W)) (V : Sq (ListWord I s × B)) (b : B) (w : W) (r : ℕ) :=
  ordinary (2*r+6+1) (boost U V b w r)

variable {V : Sq (ListWord I s × B)} {U : Sq (Pair I s × W)} {w : W} {b : B} {r : ℕ}

theorem short_iso (hv : IsIso V) (h : Sim w U (productPhase I s) η) (b : B) (r : ℕ) :
    IsIso (short U V b w r) :=
  ordinary_iso (normalized_iso (init_iso _) (regroup_iso (replace_phases hv h).actual) _ _)

theorem short_joint (hv : IsIso V) (h : Sim w U (productPhase I s) (1/2^(2*r+7)))
    (hb : avg (hit V b) ∈ Set.Icc (1/2:ℝ) 1) :
    Sim (start I s b w r) (short U V b w r) (transform I s) (1/2^r) := by
  have he : 1/(2:ℝ)^(2*r+7)+1/2^(2*r+7) ≤ 1/2^(2*r+6) := by
    rw [show 2*r+7 = (2*r+6)+1 by omega,pow_succ]
    field_simp; norm_num
  have hz := normalized_joint (init_iso _) (regroup_iso (replace_phases hv h).actual)
    transform_iso hb ((actual_block hv h b).trans he)
  refine ⟨short_iso hv h b _,transform_iso,by positivity,
    (operator_error_iff _ _ (by positivity)).mpr ?_⟩
  exact (ordinary_bound (boost U V b w r) (transform I s) (eraseStart I s b,w)).trans
    (squared_to_joint hz)

theorem batch_QFT {V : Sq (Word s × B)} (hv : IsIso V)
    (h : Sim w U (productPhase I s) (1/2^(2*r+7)))
    (hd : Near (V * init _ b) (init _ b * qft s) η) (hm : 8*(Fintype.card I:ℝ)*η ≤ 1) :
    Sim (start I s (fun _ : I => b) w r) (short U (copies I V) (fun _ => b) w r)
      (transform I s) (1/2^r) :=
  short_joint (copies_iso hv) h (average_hit_mem hv hd hm)

end HexagonV2.Erase
