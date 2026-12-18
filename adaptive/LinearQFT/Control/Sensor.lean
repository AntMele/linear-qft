import LinearQFT.Control.Packing

/-!
Input/output routines. A reply is a convenient indexing of all the
possible strings of bits obtained by a scan. The circuit reads one
bit at a time. The only adaptive scan is the Fourier measurement,
whose rotation at step i depends just on the i low bits already read.
-/

namespace LinearQFT.Control
open Assembly Factory Resource

inductive Sensor
  | toss (p m : ℕ)
  | check (x : Row) (p m : ℕ)
  | pair (x : Cell) (p : ℕ)
  | meter (x : Span) (p : ℕ)
  | discard (x : Row) (p m : ℕ)
  | release (x y : Row) (p h : ℕ)

namespace Sensor

def Reply : Sensor → Type
  | .toss p m | .check _ p m | .discard _ p m => Wires p m
  | .pair _ p => Pair p
  | .meter _ p => Word p
  | .release _ _ p h => Checks p h

instance (r : Sensor) : Fintype r.Reply := by
  cases r <;> simp only [Reply] <;> infer_instance

instance (r : Sensor) : Nonempty r.Reply := by
  cases r <;> simp only [Reply] <;> infer_instance

noncomputable def tape : (r : Sensor) → r.Reply → Tape
  | .toss p m, z => Assembly.toss (groupOrder p m) z
  | .check x _ _, z => checkTape x z
  | .pair x p, z => observe (cell x p) (pairOrder p) z
  | .meter x _, z => meterTape x z
  | .discard x p m, z => observe (group x p m) (groupOrder p m) z
  | .release x y p h, z => observe (checks x y p h) (checkOrder p h) z

def save : (r : Sensor) → r.Reply → ℕ → ℕ
  | .toss _ _,z => packRow z
  | .check _ _ _,z => packRow z
  | .pair _ _,z => packPair z
  | .meter _ _,z => unitRow z.val
  | .discard _ _ _,_ | .release _ _ _ _,_ => fun _ => 0

def width : Sensor → ℕ
  | .toss p _ | .check _ p _ | .discard _ p _ | .pair _ p
  | .meter _ p | .release _ _ p _ => p

/-- At most four single-bit reads for each iteration of the loops.
Include initialization of every packed word, even if p is zero. -/
def work : Sensor → ℕ
  | .toss p m | .check _ p m | .discard _ p m | .release _ _ p m => m*(p+1)
  | .pair _ p | .meter _ p => p

theorem limit (r : Sensor) (z : r.Reply) (i : ℕ) : r.save z i < 2^r.width := by
  cases r with
  | toss | check => exact packed_lt _ _
  | pair => exact pair_lt _ _
  | meter x p =>
    change Word p at z
    change unitRow z.val i < 2^p
    rw [unitRow]; split
    · exact ZMod.val_lt _
    · exact Nat.two_pow_pos _
  | discard | release => exact Nat.two_pow_pos _

end Sensor

structure Locations where
  left : Locator
  right : Locator
deriving Repr

def Locator.span (s : State) (x : Locator) : Span := ⟨(x.eval s).reg,(x.eval s).bit⟩
def Locations.cell (s : State) (x : Locations) : Cell := (x.left.span s,x.right.span s)
def Locations.row (s : State) (x : Locations) : Row := fun i => x.cell (s.bind i)
def Locations.weight (x : Locations) := x.left.weight + x.right.weight + 2

inductive Query
  | toss (p m : Term)
  | check (x : Locations) (p m : Term)
  | pair (x : Locations) (p : Term)
  | meter (x : Locator) (p : Term)
  | discard (x : Locations) (p m : Term)
  | release (x y : Locations) (p h : Term)
deriving Repr

def Query.eval (s : State) : Query → Sensor
  | .toss p m => .toss (min (p.eval s) s.width) (min (m.eval s) s.width)
  | .check x p m => .check (x.row s) (min (p.eval s) s.width) (min (m.eval s) s.width)
  | .pair x p => .pair (x.cell s) (min (p.eval s) s.width)
  | .meter x p => .meter (x.span s) (min (p.eval s) s.width)
  | .discard x p m => .discard (x.row s) (min (p.eval s) s.width) (min (m.eval s) s.width)
  | .release x y p h => .release (x.row s) (y.row s) (min (p.eval s) s.width) (min (h.eval s) s.width)

def Query.weight : Query → ℕ
  | .toss p m => p.weight + m.weight
  | .check x p m | .discard x p m => x.weight + p.weight + m.weight
  | .pair x p => x.weight + p.weight
  | .meter x p => x.weight + p.weight
  | .release x y p h => x.weight + y.weight + p.weight + h.weight

theorem Query.width (q : Query) (s : State) : (q.eval s).width ≤ s.width := by
  cases q <;> exact min_le_right _ _

end LinearQFT.Control
