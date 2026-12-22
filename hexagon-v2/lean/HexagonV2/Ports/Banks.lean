import HexagonV2.Ports.Address
import HexagonV2.Arrange.Words

/-!
# Which bits a record contains

The specification is per legal label. An inactive slot never tests
a table entry, even when its address is outside the data register.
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




open HexagonV2.Arrange

def yes (r : Lookup.Slot v u) (l : Word (2^v)) (a : Word (2^u)) : Prop :=
  if r.2.1 then bit a r.2.2.2.val = true else bit l r.2.2.1.val = true

structure Bank (S : Side) (p q t g m D u c : ℕ) where
  make : Correction.Data q g → Lookup.Data m (D+2) u
  computes : Computes make (c*2^u) (c*p)
  correct : ∀ (x : Correction.Data q g) (i : Fin m) (a : Label p),
    legal q t g D i.val a.1 →
    (yes (request S q D u true (i.val:Word p) a) ((make x).1 i) (make x).2 ↔
      reads S x a = true)

def Banks (c : ℕ) : Prop :=
  ∀ {p q t g m D u : ℕ}, 16 ≤ p → t+128*p ≤ q → q*(g+1)=2^p →
    0 < g → g+1 ≤ 2^q → q ≤ 2048*p → (∃ j, q = 2^j) →
    q ∣ 2^D → m*2^D=2^p → p+5 ≤ u → u ≤ 2*p →
    ∀ S, Nonempty (Bank S p q t g m D u c)

end HexagonV2.Ports
