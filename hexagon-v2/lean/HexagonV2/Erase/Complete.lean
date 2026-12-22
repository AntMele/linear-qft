import HexagonV2.Erase.Short
import HexagonV2.Simulation.Device

/-!
# End-to-end error of a batch of short transforms

The same short-word unitary is used for preparation, the two checks
and the label reader. Both product phases are approximate, including
their full workspaces.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


open HexagonV2.Simulation

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def phaseDevice (T : Test (ListWord I s) W) (b : B) (V : Sq (Word s × B)) (p : ℕ) :
    Device (Pair I s) :=
  Device.ofMatrix (phaseStart T b p) (phase T b V p)

theorem phaseDevice_correct {T : Test (ListWord I s) W} {b : B} {U : Sq (Word s × B)}
    {p ℓ k : ℕ} (ht : T.sound (transform I s) (1/2^k)) (hu : IsIso U)
    (hd : Near (U * init _ b) (init _ b * qft s) (1/2^ℓ/2))
    (hm : 4*Fintype.card I ≤ 2^ℓ) (hk : 2*p+8 ≤ k) :
    (phaseDevice T b U p).implements (productPhase I s) (1/2^p) := by
  obtain ⟨hi,hj⟩ := phase_joint ht (by positivity) hu hd (enough_precision hm) (three_errors hk)
  exact Device.ofMatrix_implements ⟨hi,product_iso,by positivity,hj⟩

def withPhases (D : Device (Pair I s)) (b : B) (V : Sq (Word s × B)) (r : ℕ) :
    Device (ListWord I s) :=
  Device.ofMatrix (start I s (fun _ : I => b) D.blank r)
    (short D.unitary (copies I V) (fun _ => b) D.blank r)

theorem withPhases_correct {D : Device (Pair I s)} {b : B} {V : Sq (Word s × B)}
    {r ℓ : ℕ} (hv : IsIso V) (hd : Near (V * init _ b) (init _ b * qft s) (1/2^ℓ/2))
    (hm : 4*Fintype.card I ≤ 2^ℓ) (h : D.implements (productPhase I s) (1/2^(2*r+7))) :
    (withPhases D b V r).implements (transform I s) (1/2^r) :=
  Device.ofMatrix_implements (batch_QFT hv (Device.sim h) hd (enough_precision hm))

def implement (T : Test (ListWord I s) W) (b : B) (U : Sq (Word s × B)) (r : ℕ) :=
  withPhases (phaseDevice T b U (2*r+7)) b U r

theorem complete {T : Test (ListWord I s) W} {b : B} {U : Sq (Word s × B)}
    {r ℓ k : ℕ} (ht : T.sound (transform I s) (1/2^k)) (hu : IsIso U)
    (hd : Near (U * init _ b) (init _ b * qft s) (1/2^ℓ/2))
    (hm : 4*Fintype.card I ≤ 2^ℓ) (hk : 4*r+22 ≤ k) :
    let D := implement T b U r
    D.implements (transform I s) (1/2^r) ∧
    Process.diamond D.channel (Process.single (transform I s)) ≤ 2*(1/2^r) := by
  have he := phaseDevice_correct (p:=2*r+7) ht hu hd hm (by omega)
  have hc := withPhases_correct (r:=r) hu hd hm he
  exact ⟨hc,Device.diamond hc⟩

end HexagonV2.Erase
