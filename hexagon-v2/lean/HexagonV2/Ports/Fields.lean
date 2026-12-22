import HexagonV2.Ports.Address
import UnitaryQFT.Synthesis.Flags

/-!
# Quantities used on a single slot

Only a primary slot tests a product. In a filler slot the independent
threshold contributes one bit of probability per bit of width on
average, leaving an exponent charge of three times the width.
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


abbrev Records (n H p : ℕ) := (Fin n → Meta p) × Sheet n H (Label p)
abbrev Field (p : ℕ) := (Bool × Bool) × Word p × Label p

def fields (z : Records n H p) : Sheet n H (Field p) :=
  fun i j => ((useAt (z.1 i) j,decide (filler (z.1 i).2.2 j)),(z.1 i).2.1,z.2 i j)

def proper (q t g D : ℕ) (f : Field p) : Prop :=
  f.1.1 = true → legal q t g D f.2.1.val f.2.2.1

def flag (q t g D : ℕ) (f : Field p) :=
  (decide (¬proper q t g D f),f.1.1 && neg f.2.2.1,f.1.1)

def query (S : Side) (q D u : ℕ) (f : Field p) :=
  request S q D u f.1.1 f.2.1 f.2.2

def amount (q : ℕ) (f : Field p) : ℕ :=
  (if f.1.1 then exponent q f.2.2 else 0) + (if f.1.2 then 3*p else 0)

def charge (q : ℕ) (f : Field p) : Word (8*p) := amount q f

def chargeMask (f : Field p) := pin f.1.1 (Label p)

def FieldCost (c : ℕ) :=
  ∀ {p q t g D u h n : ℕ}, 16 ≤ p → t+128*p ≤ q → q*(g+1)=2^p →
    (∃ j, q = 2^j) → q ∣ 2^D → D+2 ≤ p → p+5 ≤ u → u ≤ 2*p → h ≤ p →
    Computes (fields (n:=n) (H:=2^h) (p:=p)) (c*(n*2^h*(p+1))) (c*(p+1)) ∧
    (∀ S, Computes (query (p:=p) S q D u) (c*(p+1)) (c*(p+1))) ∧
    Computes (flag (p:=p) q t g D) (c*(p+1)) (c*(p+1)) ∧
    Computes (charge (p:=p) q) (c*(p+1)) (c*(p+1)) ∧
    Computes (chargeMask (p:=p)) (c*(p+1)) (c*(p+1))

end HexagonV2.Ports
