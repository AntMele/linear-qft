import HexagonV2.Combinations.Valid

/-!
# Equality for each string of uniform bits

First discard malformed labels. On every accepted string all
marks agree with the charges used in the probability estimate.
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

theorem price_test (α β : Correction.Data q g) (bits : Bits T' R' K' L')
    (hs : (T'.run bits.1).2.1 = true)
    (ha : accepted T' R' K' L' t α β bits) :
    approve T' R' K' L' q bits =
    Pay.accept (fullCost T' R' K' L' q (T'.run bits.1).1 bits.2.1)
      (due q (book R' (T'.run bits.1).1 bits.2.1)) bits.2.2.2 := by
  have hh := (sampled T' bits.1 hs).1
  have ht := Z.need_bound hh
  have hf := ((unpack T' R' K' L' q bits).mp ha.2.2).1
  rw [approve,Pay.approve,marked _ _ _ _ α β bits hs ht ha,decoded _ _ _ _ bits ht hf]
  dsimp only
  rw [dueWord_val Z,price_prod,price_prod]
  dsimp only
  rw [label_price,(Z.totals R' bits.2.1 hh).1,← add_assoc]
  rfl

theorem passes_regular (α β : Correction.Data q g) (bits : Bits T' R' K' L')
    (hs : (T'.run bits.1).2.1 = true) :
    (regular q t g Z.D (records T' R' K' L' bits) ∧ passes T' R' K' L' F' α β bits) ↔
      (accepted T' R' K' L' t α β bits ∧
        Pay.accept (fullCost T' R' K' L' q (T'.run bits.1).1 bits.2.1)
         (due q (book R' (T'.run bits.1).1 bits.2.1)) bits.2.2.2 = true) := by
  have hh := (sampled T' bits.1 hs).1
  have ht := Z.need_bound hh
  have hm : 2^Z.w ≤ 2^p := Nat.pow_le_pow_right (by decide) (Z.ww.trans Z.kk)
  have he : (heads R' Z.h ((T'.run bits.1).1,bits.2.2.1.1)).2.1 = true ↔
      inPlace T' R' K' L' bits := heads_valid R' Z.h _ _ _ ht
  have hv := checked T' R' K' L' F' α β bits hm ht
    (Z.sized (T'.run bits.1).1.1 (T'.run bits.1).1.2)
  rw [passes_iff,he]
  constructor
  · rintro ⟨hr,_,hf,hk,hl,hp⟩
    have ha := (hv hf).mp ⟨hr,hk,hl⟩
    rw [Z.price_test T' R' K' L' α β bits hs ha] at hp
    exact ⟨ha,hp⟩
  · rintro ⟨ha,hp⟩
    have hf := ((unpack T' R' K' L' q bits).mp ha.2.2).1
    obtain ⟨hr,hk,hl⟩ := (hv hf).mpr ha
    rw [← Z.price_test T' R' K' L' α β bits hs ha] at hp
    exact ⟨hr,hs,hf,hk,hl,hp⟩

end Setup

end HexagonV2.Ports
