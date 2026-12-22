import HexagonV2.Combinations.Correct
import HexagonV2.Integration.Effect
import HexagonV2.Integration.Result

/-!
# The mean of the two implemented diagonal entries

Each string either gives precisely its assigned weight or is
rejected. Averaging the resulting equality gives the correction
for every admissible entry of the overlap circuit.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000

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


namespace Setup

variable (Z : Setup p q t g s c r e B)
  (T' : HexagonV2.Degrees.Sampler (2^Z.w) p a)
  (R' : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
  (K' : Checker (2^s*2^Z.k) p (2^Z.h) r)
  (L' : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e)
  (F' : ∀ S, Bank S p q t g (2^Z.w) Z.D Z.u b)

theorem contribution (α β : Correction.Data q g) (bits : Bits T' R' K' L') :
    before T' R' K' L' F' (α,bits) * after T' R' K' L' F' (β,bits) =
      if (T'.run bits.1).2.1 then
        effect T' R' K' L' t α β (T'.run bits.1).1 bits.2.1 bits.2.2
      else 0 := by
  rw [pair_value]
  by_cases hs : (T'.run bits.1).2.1 = true
  · have hh := (sampled T' bits.1 hs).1
    rw [if_pos hs,effect]
    have hv := Z.passes_regular T' R' K' L' F' α β bits hs
    by_cases hw : accepted T' R' K' L' t α β bits ∧
        Pay.accept (fullCost T' R' K' L' q (T'.run bits.1).1 bits.2.1)
          (due q (book R' (T'.run bits.1).1 bits.2.1)) bits.2.2.2 = true
    · obtain ⟨_,hp⟩ := hv.mpr hw
      obtain ⟨hg,hc,hfit⟩ := hw.1
      have hf := ((unpack T' R' K' L' q bits).mp hfit).1
      rw [if_pos hp,if_pos ⟨hg,hc,hfit,hw.2⟩,
        decoded T' R' K' L' bits (Z.need_bound hh) hf]
    · have hnot : ¬(good R' t Z.D α β (T'.run bits.1).1 bits.2.1 ∧
          within q Z.D Z.k Z.u (book R' (T'.run bits.1).1 bits.2.1) ∧
          Fits (extraMask R' K' L' q (T'.run bits.1).1 bits.2.1)
            (extraTarget R' K' L' q (T'.run bits.1).1 bits.2.1) bits.2.2.1 ∧
          Pay.accept (fullCost T' R' K' L' q (T'.run bits.1).1 bits.2.1)
            (due q (book R' (T'.run bits.1).1 bits.2.1)) bits.2.2.2 = true) :=
        fun h => hw ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩
      rw [if_neg hnot]
      split
      · rename_i hpass
        exact dots_zero (fun hr => hw (hv.mp ⟨hr,hpass⟩))
      · rfl
  · rw [if_neg hs,if_neg (fun h => hs ((passes_iff _ _ _ _ _ _ _ _).mp h).1)]

theorem represents :
    Mean.represents q t g (before T' R' K' L' F') (after T' R' K' L' F')
      (1/2^(3*2^p)) := by
  apply Z.integrate
  apply Z.pointwise
  exact fun α β b z w => Z.contribution T' R' K' L' F' α β (b,z,w)

end Setup

end HexagonV2.Ports
