import HexagonV2.Twice.Phase
import HexagonV2.Checks.Seeds

/-!
# A batch of product phases at exponentially small joint error

The code, the two checks and the normalization are instantiated. Only
the short-word preparations use the serial generator. This theorem
does not assign a physical depth to the shared encoding network.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open UnitaryQFT.Preprocessing

def PhaseGuarantee {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}
    (T : Test (ListWord I s) W) (b : B) (U : Sq (Word s × B)) (r : ℕ) :=
  let J₀ := init (Pair I s) (phaseStart T b r)
  IsIso (phase T b U r) ∧ Near (phase T b U r * J₀) (J₀ * productPhase I s) (1/2^r)

theorem batch_phases :
    ∃ C c : ℕ, 0 < C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (E : Matrix J I ℤ) (t : ℕ),
      Fintype.card J ≤ C * Fintype.card I ∧
      HexagonV2.Network.Certificate E C ∧
      ∀ (s ℓ r : ℕ), 0 < s → C ≤ ℓ → 4*Fintype.card I ≤ 2^ℓ →
      2*r+8 ≤ ℓ*Fintype.card I / C →
      ∃ (a : ℕ) (gs : List (Gate (s+a))),
      a ≤ c*(s+ℓ) ∧ gs.length ≤ c*(s+ℓ) ∧
      let U := wordUnit gs
      let T := fromProbes E t (0:Word a) U
      PhaseGuarantee T (0:Word a) U r := by
  obtain ⟨C,hC,h⟩ := check_family
  obtain ⟨c,hc⟩ := word_tests
  refine ⟨C,c,hC,?_⟩
  intro I _ _ _
  obtain ⟨J,f,d,E,t,hn,hb,hr⟩ := h I
  refine ⟨J,f,d,E,t,hn,hb,fun s ℓ r hs hl hm hk => ?_⟩
  obtain ⟨a,gs,ha,hg,_,hu⟩ := hc s ℓ hs
  have hw := wordUnit_iso gs
  have hp := (hr s ℓ hl _ 0 _ hw hu).1
  have ht := fromProbes_sound hw (by positivity) hp
  exact ⟨a,gs,ha,hg,phase_joint ht (by positivity) hw hu (enough_precision hm) (three_errors hk)⟩

end HexagonV2.Twice
