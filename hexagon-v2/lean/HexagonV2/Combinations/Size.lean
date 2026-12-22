import HexagonV2.Combinations.Diagonal
import HexagonV2.Fields.Tests
import HexagonV2.Fields.Cost

/-!
# Both diagonal functions at the same size and depth

The record volume is linear in the padded input width. Reading
the three tables and evaluating the marks costs a constant number
of passes over these records.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 620000
set_option maxHeartbeats 2400000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}

open UnitaryQFT
variable {r e B : ℕ}

open HexagonV2.Lookup HexagonV2.Arrange
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)

variable (T : HexagonV2.Degrees.Sampler m p a)
  (R : Replicator m n p k c)
  (K : Checker n p (2^h) r)
  (L : BatchReader n h k (D+2) u e)
  (F : ∀ S, Bank S p q t g m D u b)


open HexagonV2.Mean

theorem size (s c r e B a b : ℕ) :
    ∃ C : ℕ,
    ∀ {p q t g : ℕ}, C ≤ p → ∀ (Z : Setup p q t g s c r e B)
      (T' : HexagonV2.Degrees.Sampler (2^Z.w) p a)
      (R' : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
      (K' : Checker (2^s*2^Z.k) p (2^Z.h) r)
      (L' : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e)
      (F' : ∀ S, Bank S p q t g (2^Z.w) Z.D Z.u b),
      width (Bits T' R' K' L') ≤ C*2^p ∧
      Diag (before T' R' K' L' F') (C*2^p) (C*p) ∧
      Diag (after T' R' K' L' F') (C*2^p) (C*p) := by
  obtain ⟨f,hf⟩ := field_cost
  obtain ⟨j,hj⟩ := test_cost s c r e B a b f hf
  obtain ⟨v,hv⟩ := valid_cost s c r e B a f hf
  obtain ⟨d,hd⟩ := dots_cost hf
  obtain ⟨k,hk⟩ := Local.of_fun conjunction
  obtain ⟨l,hl⟩ := output_cost
  obtain ⟨w,hw⟩ := register_size s c r e B a
  let C := w + 38*j + 164*v + d*B + 2*d + 19*k + l + 72
  refine ⟨C,?_⟩
  intro p q t g hp Z T R K L F
  have hc : j ≤ p ∧ v ≤ p ∧ w ≤ p := by unfold C at hp; omega
  have hh := hj hc.1 Z T R K L F
  obtain ⟨h₁,h₂⟩ := hv hc.2.1 Z T R K L
  have h₃ := hd (n:=2^s*2^Z.k) Z.large Z.span Z.scale Z.qdyad Z.divides Z.coarse
    Z.globalSize Z.address Z.hh
  have h₄ := h₃.mono (Nat.mul_le_mul_left d Z.slot_volume) le_rfl
  obtain ⟨ha,hb⟩ := test_diagonals T R K L F hh h₁ h₂ h₄ hk hl
  have hz : 0 < 2^p := by positivity
  have hp₁ : 0 < p := by have := Z.large; omega
  refine ⟨(hw hc.2.2 Z T R K L).1.trans (Nat.mul_le_mul_right _ (by unfold C; omega)),
    ha.mono ?_ ?_,hb.mono ?_ ?_⟩
  all_goals
    have hk₁ := Nat.le_mul_of_pos_right k hp₁
    have hk₂ := Nat.le_mul_of_pos_right k hz
    have hl₁ := Nat.le_mul_of_pos_right l hp₁
    have hl₂ := Nat.le_mul_of_pos_right l hz
    have hd₁ := Nat.le_mul_of_pos_right d hp₁
    unfold C
    ring_nf
    omega

end HexagonV2.Ports
