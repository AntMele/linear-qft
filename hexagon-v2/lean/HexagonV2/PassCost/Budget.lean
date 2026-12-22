import HexagonV2.PassCost.Phase
import HexagonV2.Physical.Device

/-!
# A uniform physical cost bound for the product-phase circuit

Each word occupies at most twice the base width. Both precision and
workspace may grow with the total number of words.
-/

noncomputable section
namespace HexagonV2.PassCost
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Checks HexagonV2.Twice HexagonV2.Erase UnitaryQFT UnitaryQFT.Preprocessing

open HexagonV2.CheckCost HexagonV2.Boost
variable {A R W X : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype R] [DecidableEq R] [Reg R] [Fintype W] [DecidableEq W] [Reg W]
  [Fintype X] [DecidableEq X] [Reg X] {n l u v w : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {s t a b d g k q r C D M P : ℕ} {E : Matrix J I ℤ}


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Simulation

def testWidth (C : ℕ) := C*(2+C)+1

omit [DecidableEq I] in
theorem test_space (p : Ingredients I s) (h : p.budget q C) (hs : s ≤ 2*q)
    (hn : Limits (Fintype.card I*q) q) :
    width (TestWork p.J s (Word p.a)) ≤ testWidth C*(Fintype.card I*q) := by
  have h₁ := h.1
  have h₂ : s+p.a ≤ (2+C)*q := by
    rw [add_mul]; exact Nat.add_le_add hs h.2.2.1
  simp only [TestWork,Probes,width_prod,width_array,width_word,width_bool]
  exact (Nat.add_le_add (Nat.mul_le_mul h₁ h₂) hn.size).trans (by unfold testWidth; ring_nf; omega)

theorem test_zero (p : Ingredients I s) :
    (testOf p).start = zeros (TestWork p.J s (Word p.a)) := by
  simp only [testOf,fromProbes,TestWork,Probes,zeros_prod,zeros_array,zeros_word,zeros_bool]

def gatesRate (H : Control) (C g l : ℕ) :=
  phaseWidth C (testWidth C) l + phaseRate H C (testWidth C) l g C

def batchPhase (p : Ingredients I s) (r : ℕ) : Device (Twice.Pair I s) :=
  phaseDevice (testOf p) (0 : Word p.a) (wordUnit p.gates) r

theorem batchPhase_cost (C l : ℕ) :
    ∃ c : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I] {s q r : ℕ} (p : Ingredients I s),
      p.budget q C → s ≤ 2*q → 0 < q → 0 < Fintype.card I → Fintype.card I ≤ 2^q →
      2*r+7 ≤ l*(Fintype.card I*q) →
      Realized (batchPhase p r) (c*(Fintype.card I*q)) (c*q) := by
  obtain ⟨H⟩ := control_exists
  obtain ⟨g,hg⟩ := coherent_budget C
  refine ⟨gatesRate H C g l,?_⟩
  intro I _ _ s q r p h hs hq hk hn hr
  have hb := Limits.batch hk hq hn
  have ht := hg p h hs hq hk hn
  rw [mul_assoc g] at ht
  have hw : width (Word p.a) ≤ C*q := by rw [width_word]; exact h.2.2.1
  have hh := test_space p h hs hb
  have hm := phase_cost H hb hs hw hh (test_zero p) ht (prepare_word s h.2.2.2) hr
  have hv := phase_space hb hs hw hh hr
  unfold batchPhase phaseDevice gatesRate
  rw [← zeros_word p.a,add_mul,add_mul]
  exact realized_matrix (phase_zero (test_zero p) r)
    (hv.trans (Nat.le_add_right _ _)) (hm.mono (Nat.le_add_left _ _) (Nat.le_add_left _ _))

end HexagonV2.PassCost
