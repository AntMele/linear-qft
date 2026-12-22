import HexagonV2.Checks.Accuracy
import HexagonV2.Gates.Optimal

/-!
# Instantiating the new checks with finite-gate word preparations

We reuse a checked serial circuit only on one short word. The full
list is checked coherently by the new construction. The size of one
word test is linear in its width and requested bit precision.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

open UnitaryQFT.Preprocessing

def wordUnit {a s : ℕ} (gs : List (Gate (s+a))) := physical (plainWires s) gs

theorem wordUnit_iso {a s : ℕ} (gs : List (Gate (s+a))) : IsIso (wordUnit gs) :=
  (physical_cost (plainWires s) gs).iso

theorem word_tests :
    ∃ c : ℕ, ∀ s ℓ : ℕ, 0 < s →
    ∃ (a : ℕ) (gs : List (Gate (s+a))),
    a ≤ c*(s+ℓ) ∧ gs.length ≤ c*(s+ℓ) ∧ Scheduled gs (c*(s+ℓ)) ∧
    Near (wordUnit gs * init (Word s) (0 : Word a)) (init (Word s) (0 : Word a) * qft s) (1/2^ℓ/2) := by
  obtain ⟨C,gen,h⟩ := serial_generator
  refine ⟨2*C,fun s ℓ hs => ?_⟩
  let v := gen s ℓ hs
  have hv := h s ℓ hs (1/2^ℓ) le_rfl
  have hw : Nat.clog 2 (2*s) ≤ 2*s :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hsize : v.workBits ≤ 2*C*(s+ℓ) := by
    refine le_trans (Nat.le_succ _) (hv.space.trans ?_)
    rw [mul_comm 2 C,mul_assoc]
    apply Nat.mul_le_mul_left; omega
  have hg : v.plain.length ≤ 2*C*(s+ℓ) :=
    hv.gates.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨_,v.plain,hsize,hg,serial _ hg,(operator_error_iff _ _ (by positivity)).mpr ?_⟩
  exact physical_joint (plainWires s) v.plain (by positivity) hv.plain.joint

open scoped Matrix.Norms.L2Operator

theorem implemented_checks :
    ∃ C c : ℕ, 0 < C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (E : Matrix J I ℤ) (t : ℕ),
      Fintype.card J ≤ C * Fintype.card I ∧
      HexagonV2.Network.Certificate E C ∧
      ∀ (s ℓ : ℕ), 0 < s → C ≤ ℓ →
      ∃ (a : ℕ) (gs : List (Gate (s+a))),
      a ≤ c*(s+ℓ) ∧ gs.length ≤ c*(s+ℓ) ∧
      let U := wordUnit gs
      let η := 1 / (2:ℝ)^(ℓ*Fintype.card I / C)
      Accurate E t 0 U η ∧ ∀ y, IsIso (check E t 0 U y) ∧
        ‖zeroBlock (checkInit I J s (0 : Word a)) (check E t 0 U y) - projector (transform I s) y‖ ≤ η := by
  obtain ⟨C,hC,h⟩ := check_family
  obtain ⟨c,hc⟩ := word_tests
  refine ⟨C,c,hC,?_⟩
  intro I _ _ _
  obtain ⟨J,f,d,E,t,hn,hb,hr⟩ := h I
  refine ⟨J,f,d,E,t,hn,hb,fun s ℓ hs hl => ?_⟩
  obtain ⟨a,gs,ha,hg,_,hu⟩ := hc s ℓ hs
  exact ⟨a,gs,ha,hg,hr s ℓ hl _ 0 _ (wordUnit_iso gs) hu⟩

end HexagonV2.Checks
