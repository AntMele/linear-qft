import HexagonV2.Plug.Amplify
import HexagonV2.Plug.Parameters

/-!
# Overlapping circuit built out of approximate short transforms

For each P, the two word widths use the same constant in the cost
of a seed and the number of additions. The returned plan specifies
the isometry and the final discard map. The superposition of correction
terms and the corresponding tests are still ideal.
-/

noncomputable section
namespace HexagonV2.Plug
open HexagonV2.Twice HexagonV2.Checks HexagonV2.Simulation HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {q g s : ℕ} {η : ℝ}
open HexagonV2.Correction UnitaryQFT.Taylor
variable {r d l p k : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

attribute [local instance] Correction.seqDec

open HexagonV2.Erase (Ingredients short_transforms)

structure Batches (l : ℕ) where
  positive : 0 < overlapCount l
  wide : Ingredients (Fin (overlapCount l)) (eighth l*8*2)
  small : Ingredients (Fin (overlapCount l)) (eighth l*8)

def Batches.circuit (b : Batches l) :=
  pass (b.wide.device (2^l+2)) (b.small.device (2^l+2)) b.positive (eighth l*7) (order l)

def Batches.plan (b : Batches l) (hl : 16 ≤ l) :=
  (finish b.circuit (2^l)).cast (width hl)

def Batches.cost (b : Batches l) (C : ℕ) :=
  b.wide.budget (eighth l*8) C ∧ b.small.budget (eighth l*8) C

theorem batch_overlap :
    ∃ C : ℕ, ∀ (l : ℕ) (hl : 16 ≤ l), ∃ b : Batches l,
      b.cost C ∧ (b.plan hl).meets (qft (2^l)) (2^l/4) := by
  obtain ⟨C,h⟩ := short_transforms
  refine ⟨C,?_⟩
  intro l hl
  obtain ⟨hq,hg,hk,hr⟩ := batch_bounds hl
  let I := Fin (overlapCount l)
  haveI : Nonempty I := ⟨⟨0,hg⟩⟩
  have hc : Fintype.card I = overlapCount l := Fintype.card_fin _
  rw [← hc] at hk hr
  obtain ⟨D,hD,hd,_⟩ := h I (eighth l*8) (eighth l*8*2) (2^l+2) (by omega)
    (by omega) hk hr
  obtain ⟨E,hE,he,_⟩ := h I (eighth l*8) (eighth l*8) (2^l+2) hq (by omega) hk hr
  let b : Batches l := ⟨hg,D,E⟩
  have ht := (eighth_bounds (l:=l) (by omega)).1
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have hu := pass_correct hd he hg (eighth l*7) (order l)
  refine ⟨b,⟨hD,hE⟩,?_⟩
  rw [← qubit_fourier]
  apply Plan.meets_cast
  exact finish_correct hu (by omega : 1 ≤ l) (count_le _) (by omega) (degree_bound hl)
    (by omega) (scalar_ok (by omega) (count_le l))

end HexagonV2.Plug
