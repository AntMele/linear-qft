import HexagonV2.Ports.Read
import HexagonV2.Ports.Remote
import HexagonV2.Routed.Semantics
import HexagonV2.Degrees.Sampler
import HexagonV2.Pay.Cost

/-!
# Specifying the marks of a successful sample

The degree marks have already been sampled. For a fixed pair of
degree vectors, we only need marks for routing, sorting and lookup.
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


abbrev Trial (n h p : ℕ) := Sheet n (2^h) (Label p) × Draw n p (2^h)

abbrev Extra := R.Coins × K.Coins × (Side → L.Coins)

abbrev Bits := T.Coins × Trial n h p × Extra R K L × Pay.Coins (8*2^p)

abbrev Masks := T.Coins × Sheet n (2^h) (Label p) × Extra R K L

def path (h : ℕ) (y : Transport.Degrees m p) : Labels m n p :=
  R.labels (need h y)

def book (y : Transport.Degrees m p) (z : Trial n h p) : Records n (2^h) p :=
  layout y.1 y.2 (path R h y) z.1

def extraMask (q : ℕ) (y : Transport.Degrees m p) (z : Trial n h p) : Extra R K L :=
  (R.mask (need h y), K.mask (book R y z).1, charged L q (book R y z))

def extraTarget (q : ℕ) (y : Transport.Degrees m p) (z : Trial n h p) : Extra R K L :=
  (R.expected (need h y), K.expected ((book R y z).1, z.2), targets L q (book R y z))

def baseCost (y : Transport.Degrees m p) :=
  price (T.mask y) + width (Label p)*degree y.1

def fullCost (q : ℕ) (y : Transport.Degrees m p) (z : Trial n h p) :=
  baseCost T y + price (extraMask R K L q y z)

theorem base_bound (hp : 16 ≤ p) (y : Transport.Degrees m p) :
    baseCost T y ≤ 9 * p * degree y.1 := by
  have hw : width (Label p) ≤ 5*p := by rw [width_label]; omega
  unfold baseCost
  calc
    _ ≤ 4*p*degree y.1 + 5*p*degree y.1 :=
      Nat.add_le_add (T.price_le y) (Nat.mul_le_mul_right _ hw)
    _ = _ := by ring

theorem sort_bound (hs : 2*r*(p+1)^3 ≤ p*2^h) (hx : Requested d addr)
    (hd : Sized (2^h) x J d) :
    price (K.mask (describe x J addr)) ≤ p*(degree x + degree J) := by
  have hh : 0 < 2^h := by positivity
  apply (K.price_le x J d addr hx hd).trans
  apply (Nat.mul_le_mul_right_iff hh).mp
  calc
    _ = r * (p+1)^3 * (2*(total x+total J)/2^h * 2^h) := by ring
    _ ≤ r * (p+1)^3 * (2*(total x+total J)) :=
      Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 2*r*(p+1)^3 * (total x+total J) := by ring
    _ ≤ p*2^h * (total x+total J) := Nat.mul_le_mul_right _ hs
    _ = _ := by unfold total degree Multiplicity.values; ring

end HexagonV2.Ports
