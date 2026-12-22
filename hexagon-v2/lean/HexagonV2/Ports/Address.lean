import HexagonV2.Atoms.Terms
import HexagonV2.Lookup.BatchContract
import HexagonV2.Expansion.Layout

/-!
# Addresses for the input bit, output bit and scalar digit

Each record contains one local table per test. Its first two input
segments cover the current and preceding intervals. The third segment
covers the current offsets. Only earlier input bits and late scalar
digits need a global read.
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


inductive Side where
  | low | high | digit
deriving DecidableEq, Fintype

def far (S : Side) (D i : ℕ) (a : Label p) : Bool :=
  match S with
  | .low => !shift a.1 && decide (left a.1 / 2^D + 1 < i)
  | .high => false
  | .digit => decide (2^D ≤ a.2.val)

def here (S : Side) (q D i : ℕ) (a : Label p) : ℕ :=
  match S with
  | .low =>
    if shift a.1 then 2*2^D + ((q*word a.1 + left a.1) % 2^D)
    else (if left a.1 / 2^D < i then 2^D else 0) + left a.1 % 2^D
  | .high => (if hi a.1 then 2^D else 0) + (q*word a.1+right a.1) % 2^D
  | .digit => a.2.val % 2^D

def there (S : Side) (a : Label p) : ℕ :=
  match S with
  | .low => left a.1
  | .high => 0
  | .digit => a.2.val

def request (S : Side) (q D u : ℕ) (live : Bool) (i : Word p) (a : Label p) :
    Lookup.Slot (D+2) u :=
  (live,far S D i.val a,here S q D i.val a,there S a)

def ask (S : Side) (q D u : ℕ) (head : Fin n → Meta p) (z : Sheet n (2^h) (Label p)) :
    Lookup.Batch n h (D+2) u :=
  fun i j => request S q D u (useAt (head i) j) (head i).2.1 (z i j)

def reads (S : Side) (x : Correction.Data q g) (a : Label p) : Bool :=
  match S with
  | .low => lowTest x a.1
  | .high => highTest x a.1
  | .digit => Circle.digit a.2

end HexagonV2.Ports
