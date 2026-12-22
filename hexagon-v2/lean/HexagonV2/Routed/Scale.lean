import HexagonV2.Routed.Size
import HexagonV2.Routed.Cost
import HexagonV2.Combinations.Circuit
import HexagonV2.Lookup.Budget

/-!
# Costs measured in bits of the full correction layer

The volume inequality bounds the work on slots. We use the separate
bound on sorting for the comparator keys.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open HexagonV2.Transport HexagonV2.Marks

variable {p q t g m D h u v w n H k a b c s r e B : ℕ}
  {A : Type} [Reg A] [Fintype A] [DecidableEq A]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open HexagonV2.Atoms HexagonV2.Lookup

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 2400000

namespace Setup

variable (Z : Setup p q t g s c r e B)

include Z in
theorem power_scale : Scale (2^p) p :=
  ⟨by positivity,by have := Z.large; omega,
    Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem sampler_cost (T : HexagonV2.Degrees.Sampler (2^Z.w) p a) :
    Cost (2^p) p (2*a) T.run := by
  have hw := (Nat.mul_le_mul_left (2^Z.w) Z.localSize).trans_eq Z.groups
  apply Cost.of_comp T.computes
  · exact (Nat.mul_le_mul_left a hw).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left a (by have := Z.large; omega)

theorem heads_estimate {b : ℕ} (hb : HeadsCost c b)
    (R : Replicator (2^Z.w) n p Z.k c) :
    Cost (2^p) p (b*(B+2)) (heads R Z.h) := by
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) Z.ww
  have hw : 2^Z.k*(p+1) ≤ B*2^p := by
    have hh := Nat.le_mul_of_pos_left (2^Z.k) (by positivity : 0 < 2^s)
    exact (Nat.mul_le_mul_right _ (hh.trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^Z.h)))).trans Z.slot_volume
  apply Cost.of_comp (hb R hm Z.kk Z.hh)
  · rw [mul_assoc, mul_assoc b (B+2)]
    exact Nat.mul_le_mul_left b (hw.trans (Nat.mul_le_mul_right _ (by omega)))
  · rw [mul_assoc b (B+2)]
    exact Nat.mul_le_mul_left b (by rw [add_mul]; have := Z.large; omega)

theorem checker_cost (K : Checker (2^s*2^Z.k) p (2^Z.h) r) :
    Cost (2^p) p (r*(2*B+2)) K.run := by
  apply Cost.of_comp K.computes
  · rw [mul_assoc, mul_assoc r (2*B+2)]
    apply Nat.mul_le_mul_left r
    rw [mul_add, ← mul_assoc _ (2^Z.h), add_mul, mul_assoc 2]
    have := Z.slot_volume
    have := Z.sortBound
    omega
  · rw [mul_assoc r (2*B+2)]
    exact Nat.mul_le_mul_left r (by rw [add_mul]; have := Z.large; omega)

theorem lookup_charge (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e) :
    Cost (2^p) p (e*(2*B+3)) L.charge := by
  apply Cost.of_comp L.costs
  · rw [mul_assoc e (2*B+3), add_mul, mul_assoc 2]
    exact Nat.mul_le_mul_left e (by have := Z.localBound; have := Z.globalBound; omega)
  · rw [mul_assoc e (2*B+3)]
    exact Nat.mul_le_mul_left e (by rw [add_mul]; have := Z.large; have := Z.address; omega)

theorem questions_cost {f : ℕ} (hf : FieldCost f) (S : Side) :
    Cost (2^p) p (f*(2*B+4))
      (questions (n:=2^s*2^Z.k) (h:=Z.h) (p:=p) S q Z.D Z.u) := by
  let n := 2^s*2^Z.k
  let H := 2^Z.h
  obtain ⟨hh,hq,_⟩ := hf (n:=n) Z.large Z.span Z.scale Z.qdyad Z.divides Z.coarse
    Z.globalSize Z.address Z.hh
  have ht := hh.seq (((hq S).rows (Fin H)).rows (Fin n))
  simp only [Fintype.card_fin] at ht
  apply Cost.of_comp ht
  · have hN := Nat.mul_le_mul_left f (show n*H*(p+1) ≤ B*2^p from Z.slot_volume)
    change f*(n*H*(p+1)) + n*(H*(f*(p+1))) ≤ _
    ring_nf at hN ⊢
    omega
  · rw [← mul_add, mul_assoc f (2*B+4), add_mul]
    exact Nat.mul_le_mul_left _ (by have := Z.large; omega)

end Setup

end HexagonV2.Ports
