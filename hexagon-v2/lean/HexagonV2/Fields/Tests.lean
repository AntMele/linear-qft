import HexagonV2.Routed.Tickets

/-!
# Cost of the three tests of the data

Each bank makes a separate array of words. The replicator routes
the local words by the same rank choices used in the ticket.
Its depth depends on the logarithm of the word length.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open HexagonV2.Lookup HexagonV2.Transport
open UnitaryQFT.Preprocessing.Wired
open scoped HexagonV2.Arrange

variable {p q t g m D h u v w n H k a b c s r e B : ℕ}

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 960000
set_option maxHeartbeats 2400000

namespace Setup

variable (Z : Setup p q t g s c r e B)

theorem lookup_verify (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e) :
    Cost (2^p) p (e*(2*B+3)) L.verify := by
  apply Cost.of_comp L.computes
  · rw [mul_assoc e (2*B+3), add_mul, mul_assoc 2]
    exact Nat.mul_le_mul_left e (by have := Z.localBound; have := Z.globalBound; omega)
  · rw [mul_assoc e (2*B+3)]
    exact Nat.mul_le_mul_left e (by rw [add_mul]; have := Z.large; have := Z.address; omega)

theorem bank_estimate {S : Side} (F : Bank S p q t g (2^Z.w) Z.D Z.u b) :
    Cost (2^p) p (b*(B+1)) F.make := by
  apply Cost.of_comp F.computes
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Z.globalBound.trans (Nat.mul_le_mul_right _ (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))

theorem payload_estimate {d : ℕ} (hd : PayloadCost c d)
    (R : Replicator (2^Z.w) n p Z.k c) :
    Cost (2^p) p (d*(2*B+3)) (payload R Z.h (Word (2^(Z.D+2)))) := by
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) Z.ww
  have hw : 2^Z.k * 2^(Z.D+2) ≤ B*2^p :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^s))).trans
      Z.localBound
  have hh : 2^Z.k * (p+1) ≤ B*2^p :=
    (Nat.mul_le_mul_left _ (Z.localSize.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right Z.D 2)))).trans hw
  have hl : Nat.clog 2 (2^(Z.D+2)) ≤ Z.D+2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le_rfl
  apply Cost.of_comp (hd R hm Z.kk Z.hh (Word (2^(Z.D+2))))
  · rw [width_word, mul_assoc, mul_assoc d, add_assoc, mul_add, add_mul, mul_assoc 2]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [width_word, mul_assoc d]
    exact Nat.mul_le_mul_left _ (by rw [add_mul]; have := Z.large; have := Z.coarse; omega)

end Setup

theorem deliver_cost (s c r e B a b : ℕ) :
    ∃ C : ℕ, ∀ {p q t g : ℕ},
    ∀ (Z : Setup p q t g s c r e B)
      (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
      (R : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
      (K : Checker (2^s*2^Z.k) p (2^Z.h) r)
      (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e)
      (F : ∀ S, Bank S p q t g (2^Z.w) Z.D Z.u b) (S : Side),
    Cost (2^p) p C (deliver T R K L F S) := by
  obtain ⟨d,hd⟩ := payload_cost c
  refine ⟨?C,?_⟩
  swap
  intro p q t g Z T R K L F S
  have hs := Z.power_scale
  have hw := R.width_le.trans (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (by decide : 0 < 2) Z.kk))
  have hr : Cost (2^p) p (10*(c+1)) (fun z : Bits T R K L => z.2.2.1.1) :=
    ((((Cost.copy hs hw).onFirst (K.Coins × (Side → L.Coins))).onFirst
      (Pay.Coins (8*2^p))).onSecond (Trial (2^s*2^Z.k) Z.h p)).onSecond T.Coins
  have ht := (Z.sampler_cost T).onFirst
    (Trial (2^s*2^Z.k) Z.h p × Extra R K L × Pay.Coins (8*2^p))
  have hb := (Z.bank_estimate (F S)).onFirst (Bits T R K L)
  have hc := ((ht.fst hs).onSecond (Correction.Data q g)).fork (hb.fst hs)
  have hy := (hc.fork (hr.onSecond (Correction.Data q g))).seq (Z.payload_estimate hd R)
  exact hy.fork (hb.snd hs)

theorem test_cost (s c r e B a b f : ℕ) (hf : FieldCost f) :
    ∃ C : ℕ, ∀ {p q t g : ℕ}, C ≤ p →
    ∀ (Z : Setup p q t g s c r e B)
      (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
      (R : Replicator (2^Z.w) (2^s*2^Z.k) p Z.k c)
      (K : Checker (2^s*2^Z.k) p (2^Z.h) r)
      (L : BatchReader (2^s*2^Z.k) Z.h Z.k (Z.D+2) Z.u e)
      (F : ∀ S, Bank S p q t g (2^Z.w) Z.D Z.u b) (S : Side),
    Computes (test T R K L F S) (C*2^p) (C*p) := by
  obtain ⟨d,hd⟩ := tickets_cost s c r e B a f hf
  obtain ⟨j,hj⟩ := deliver_cost s c r e B a b
  refine ⟨d+j+e*(2*B+3),?_⟩
  intro p q t g hp Z T R K L F S
  have ht : Cost (2^p) p d (ticket T R K L q S) := hd (by omega) Z T R K L S
  have hx := (ht.onSecond (Correction.Data q g)).fork (hj Z T R K L F S)
  exact (hx.seq (Z.lookup_verify L)).comp

end HexagonV2.Ports
