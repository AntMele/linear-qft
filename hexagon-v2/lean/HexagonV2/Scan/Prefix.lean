import HexagonV2.Scan.Indices

/-!
# Parallel composition of consecutive updates

Pair consecutive updates and recursively compute the state before
each pair. The state before its second member needs just one further
update. This works also for noninvertible updates.
-/

noncomputable section
namespace HexagonV2.Scan
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


abbrev Step (A : Type) := A → A

def before (x : Fin n → Step A) : ℕ → Step A
  | 0 => id
  | i+1 => if h : i < n then x ⟨i,h⟩ ∘ before x i else before x i

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem before_step (x : Fin n → Step A) (i : ℕ) (h : i < n) :
    before x (i+1) = x ⟨i,h⟩ ∘ before x i := by
  rw [before,dif_pos h]

def scan (x : Fin n → Step A) (i : Fin n) : Step A := before x i.val

def collapse (y : Step A × Step A) : Step A := y.2 ∘ y.1
def expand (y : Step A × Step A × Step A) : Step A × Step A := (y.1,y.2.1 ∘ y.1)

def together (x : Fin (n*2) → Step A) (i : Fin n) :=
  collapse (x (even i),x (odd i))

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem even_before (x : Fin (n*2) → Step A) (i : ℕ) (h : i ≤ n) :
    before x (2*i) = before (together x) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1) = (2*i+1)+1 by omega,before_step x _ (by omega),
      before_step x _ (by omega),ih (by omega),before_step _ _ (by omega)]
    rfl

omit [Reg A] in
theorem scan_pair (x : Fin (n*2) → Step A) :
    pairs n _ (scan x) = fun i => expand (scan (together x) i,pairs n _ x i) := by
  funext i
  change (before x (2*i.val),before x (2*i.val+1)) =
    (before (together x) i.val,x (even i) ∘ before (together x) i.val)
  rw [before_step _ _ (by omega),even_before _ _ i.isLt.le]
  rfl

theorem padded_before (x : Fin n → Step A) (h : n ≤ m) (i : ℕ) (hi : i ≤ n) :
    before (padded (m:=m) x) i = before x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [before_step _ _ (by omega),before_step _ _ (by omega),ih (by omega)]
    simp only [padded,dif_pos (show i < n by omega)]

end HexagonV2.Scan
