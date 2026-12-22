import HexagonV2.Combinations.Size
import HexagonV2.Parameters.Available
import HexagonV2.Transport.Family
import HexagonV2.Lookup.Batch
import HexagonV2.Factorial.Checker
import HexagonV2.Banks.All

/-!
# The weighted correction with a linear gate count and logarithmic depth

All component constants are chosen before the input width. We
then instantiate the routing, order checks and three bit tables
with the same parameters that were used to bound the error.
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

theorem correction : Mean.Nonconstant := by
  obtain ⟨s,c,⟨U⟩⟩ := HexagonV2.Transport.family
  obtain ⟨a,hs⟩ := HexagonV2.Degrees.sampler
  obtain ⟨r,hk⟩ := HexagonV2.Factorial.checker
  obtain ⟨e,hl⟩ := HexagonV2.Lookup.batch_reading U
  obtain ⟨b,hb⟩ := banks
  obtain ⟨B,p₀,hp⟩ := available s c r e
  obtain ⟨C,hC⟩ := size s c r e B a b
  refine ⟨C,max p₀ C,?_⟩
  intro p h
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp h
  obtain ⟨Z⟩ := hp p h₀
  obtain ⟨T⟩ := hs (Z.ww.trans Z.kk)
  let R := U.replicate (2^Z.w) p Z.k (Nat.pow_le_pow_right (by decide) Z.ww)
  have hc : Nonempty (Checker (2^s*2^Z.k) p (2^Z.h) r) := by
    rw [← pow_add]
    exact hk Z.rr Z.hh
  obtain ⟨K⟩ := hc
  obtain ⟨L⟩ := hl _ _ _ _ _ (Z.coarse.trans ((Nat.le_add_right p 5).trans Z.globalSize))
    Z.slots Z.small Z.big
  have hf := hb Z.large Z.span Z.scale Z.qpos Z.count Z.qle Z.qdyad Z.divides Z.groups
    Z.globalSize Z.address
  let F := fun S => Classical.choice (hf S)
  obtain ⟨hw,hd,hq⟩ := hC h₁ Z T R K L F
  exact ⟨Bits T R K L,inferInstance,inferInstance,inferInstance,
    before T R K L F,after T R K L F,hw,hd,hq,Z.represents T R K L F⟩

theorem restores : HexagonV2.Frame.Restores := Mean.sufficient correction

end HexagonV2.Ports
