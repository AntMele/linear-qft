import HexagonV2.Ports.Fields
import HexagonV2.Correction.Parameters

/-!
# Numerical conditions for one correction layer

There are 2^w intervals of 2^D bits each, and 2^h slots per
record. The register for a global address has u bits. Constants c,
r and e bound the description lengths of the replicator, factorial
checker and bit reader. The common constant B bounds the widths.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}


structure Setup (p q t g s c r e B : ℕ) where
  D : ℕ
  w : ℕ
  h : ℕ
  k : ℕ
  u : ℕ
  large : 16 ≤ p
  span : t+128*p ≤ q
  scale : q*(g+1) = 2^p
  groups : 2^w*2^D = 2^p
  qpos : 0 < g
  count : g+1 ≤ 2^q
  qle : q ≤ 2048*p
  qdyad : ∃ j, q = 2^j
  divides : q ∣ 2^D
  coarse : D+2 ≤ p
  localSize : p+1 ≤ 2^D
  globalSize : p+5 ≤ u
  address : u ≤ 2*p
  ww : w ≤ k
  kk : k ≤ p
  rr : s+k ≤ 2*p
  hh : h ≤ p
  room : 2^w + (Select.slots p + extra p) / 2^h ≤ 2^k
  remote : 64*2^p ≤ 2^k*2^D
  slots : (2^s*2^k)*2^h*(u+1) ≤ 2^u
  small : 2^h*(D+2+1)^4 ≤ 2^(D+2)
  big : 2^k*(u+1)^4 ≤ 2^u
  costCopy : c ≤ p
  costSort : 2*r*(p+1)^3 ≤ p*2^h
  costHere : 3*e*(D+2+1)^3 ≤ p
  costThere : 48*e*(u+1)^3 ≤ 2^D
  localBound : (2^s*2^k)*2^(D+2) ≤ B*2^p
  sortBound : (2^s*2^k)*(p+1)^3 ≤ B*2^p
  globalBound : 2^u ≤ B*2^p

def Available (s c r e B p₀ : ℕ) :=
  ∀ p : ℕ, p₀ ≤ p → Nonempty
    (Setup p (Correction.eighth p * 8) (Correction.eighth p * 7)
      (Correction.overlapCount p) s c r e B)

end HexagonV2.Ports
