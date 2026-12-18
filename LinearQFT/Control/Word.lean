import LinearQFT.Assembly.Encoded

/-!
The controller uses a fixed expression language. Its input consists of
the precomputed graph table, a field width and a stack of finite rows.
Counters are rows of length one. New scopes add one row at the front.

There is no general multiplication instruction. Shifts are bounded by
the field width. The size of an expression and its constants are fixed
before the input length and the measurement outcomes are chosen.
-/

namespace LinearQFT.Control
open Assembly

structure State where
  width : ℕ
  table : DecodeRAM.Mem
  rows : ℕ → ℕ → ℕ

def State.push (s : State) (r : ℕ → ℕ) : State :=
  {s with rows := fun j => match j with | 0 => r | k+1 => s.rows k}

def unitRow (x : ℕ) : ℕ → ℕ := fun i => if i = 0 then x else 0
def State.bind (s : State) (x : ℕ) := s.push (unitRow x)

inductive Unary
  | half
  | pow2
  | complement
deriving Repr

inductive Binary
  | add
  | sub
  | min
  | low
  | shl
  | test
  | lt
  | eq
  | col
deriving Repr

def Unary.eval (s : State) : Unary → ℕ → ℕ
  | .half,a => a/2
  | .pow2,a => 2^(min a s.width)
  | .complement,a => 1-a

def Binary.eval (s : State) : Binary → ℕ → ℕ → ℕ
  | .add,a,b => a+b
  | .sub,a,b => a-b
  | .min,a,b => Min.min a b
  | .low,a,b => a % 2^(Min.min b s.width)
  | .shl,a,b => a <<< Min.min b s.width
  | .test,a,b => (a.testBit b).toNat
  | .lt,a,b => (decide (a < b)).toNat
  | .eq,a,b => (decide (a = b)).toNat
  | .col,a,b => s.table .col a b % 2^s.width

inductive Term
  | lit (n : ℕ)
  | load (row : ℕ) (index : Term)
  | unary (op : Unary) (v : Term)
  | binary (op : Binary) (v w : Term)
  | ite (cond yes no : Term)
deriving Repr

namespace Term

def eval (s : State) : Term → ℕ
  | .lit n => n
  | .load i k => s.rows i (eval s k)
  | .unary op v => op.eval s (eval s v)
  | .binary op v w => op.eval s (eval s v) (eval s w)
  | .ite c a b => if eval s c = 0 then eval s b else eval s a

def lift : Term → Term
  | .lit n => .lit n
  | .load i k => .load (i+1) k.lift
  | .unary op v => .unary op v.lift
  | .binary op v w => .binary op v.lift w.lift
  | .ite c a b => .ite c.lift a.lift b.lift

theorem eval_lift (s : State) (r : ℕ → ℕ) (e : Term) :
    e.lift.eval (s.push r) = e.eval s := by
  induction e with
  | lit => rfl
  | load i k ih => rw [lift,eval,ih]; rfl
  | unary op v ih => rw [lift,eval,ih]; cases op <;> rfl
  | binary op v w hv hw => rw [lift,eval,hv,hw]; cases op <;> rfl
  | ite c a b hc ha hb => rw [lift,eval,hc,ha,hb]; rfl

/-- A fixed upper bound on the register operations, also allowing
for accessing the indicated stack slot. -/
def weight : Term → ℕ
  | .lit n => Nat.log 2 n + 2
  | .load i k => k.weight+i+1
  | .unary _ a => a.weight + 1
  | .binary _ a b => a.weight + b.weight + 1
  | .ite c a b => c.weight+a.weight+b.weight+1

theorem positive (e : Term) : 0 < e.weight := by cases e <;> simp [weight]

end Term

end LinearQFT.Control
