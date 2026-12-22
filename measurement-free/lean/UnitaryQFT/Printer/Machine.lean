import UnitaryQFT.Classical.DyadicRun

/-! Programs for printing the short gate list. A cell holds an integer, two references or a tape of references. Following or making a reference costs one step. Arithmetic pays for all operand and result bits. Scanning a tape charges for each node visited or copied.

Only the input and two-index reads from a fixed bank of prepared tables are available to a program. In particular there is no instruction for calling an arbitrary wire map. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

mutual
  inductive Cell where
    | num (w : ℕ)
    | pair (x y : Cell)
    | store (l : Tape)
  inductive Tape where
    | nil
    | cons (x : Cell) (tail : Tape)
end

instance : Inhabited Cell := ⟨.num 0⟩

def Tape.ofList : List Cell → Tape
  | [] => .nil
  | x :: l => .cons x (ofList l)

def Tape.toList : Tape → List Cell
  | .nil => []
  | .cons x t => x :: t.toList

def Cell.tape (l : List Cell) := Cell.store (Tape.ofList l)

theorem Tape.toList_ofList (l : List Cell) : (Tape.ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a t h => exact congrArg (List.cons a) h

theorem Tape.ofList_toList (t : Tape) : Tape.ofList t.toList = t := by
  match t with
  | .nil => rfl
  | .cons a t => exact congrArg (Tape.cons a) (ofList_toList t)

def Cell.val : Cell → ℕ
  | .num x => x
  | _ => 0

def Cell.left : Cell → Cell
  | .pair x _ => x
  | _ => .num 0

def Cell.right : Cell → Cell
  | .pair _ x => x
  | _ => .num 0

def Cell.list : Cell → List Cell
  | .store t => t.toList
  | _ => []

@[simp] theorem Cell.list_tape (l : List Cell) : (Cell.tape l).list = l :=
  Tape.toList_ofList l

theorem Cell.tape.injEq (u v : List Cell) : (Cell.tape u = Cell.tape v) = (u = v) :=
  propext ⟨fun h => by simpa only [Cell.list_tape] using congrArg Cell.list h,congrArg _⟩

abbrev Bank := ℕ → ℕ → ℕ

inductive Op where
  | add | sub | mul | div | mod | power | log | clog | sqrt
  | le | lt | eq | and | xor | digit | shr | read
  deriving DecidableEq

def Op.apply (t : Bank) (x y : ℕ) : Op → ℕ
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x/y
  | .mod => x%y
  | .power => x^y
  | .log => Nat.log x y
  | .clog => Nat.clog x y
  | .sqrt => Nat.sqrt x
  | .le => (decide (x ≤ y)).toNat
  | .lt => (decide (x < y)).toNat
  | .eq => (decide (x = y)).toNat
  | .and => x &&& y
  | .xor => x ^^^ y
  | .digit => (x.testBit y).toNat
  | .shr => x >>> y
  | .read => t x y

def price (x y z : ℕ) := (x.size+y.size+z.size+2)^4

inductive Prog where
  | input
  | lit (n : ℕ)
  | fork (a b : Prog)
  | left (a : Prog)
  | right (a : Prog)
  | bind (a b : Prog)
  | op (o : Op) (a b : Prog)
  | branch (test yes no : Prog)
  | empty
  | single (a : Prog)
  | append (a b : Prog)
  | rev (a : Prog)
  | range (n body : Prog)
  | walk (items body : Prog)
  | loop (n start step : Prog)

abbrev Run := Charged Cell

def scan {I : Type} (l : List I) (f : I → Run) : Run :=
  let v := l.map f
  ⟨.tape (v.flatMap fun r => r.out.list),
    (v.map fun r => 1+r.cost+r.out.list.length).sum⟩

def iterate (f : ℕ → Cell → Run) (start : Run) : ℕ → Run
  | 0 => start
  | k+1 =>
    let u := iterate f start k
    let v := f k u.out
    ⟨v.out,u.cost+v.cost+(k.size+1)⟩

def Prog.run (t : Bank) : Prog → Cell → Run
  | .input,x => ⟨x,1⟩
  | .lit n,_ => ⟨.num n,n.size+1⟩
  | .fork a b,x =>
    let u := a.run t x
    let v := b.run t x
    ⟨.pair u.out v.out,u.cost+v.cost+1⟩
  | .left a,x =>
    let u := a.run t x
    ⟨u.out.left,u.cost+1⟩
  | .right a,x =>
    let u := a.run t x
    ⟨u.out.right,u.cost+1⟩
  | .bind a b,x =>
    let u := a.run t x
    let v := b.run t u.out
    ⟨v.out,u.cost+v.cost+1⟩
  | .op o a b,x =>
    let u := a.run t x
    let v := b.run t x
    let z := o.apply t u.out.val v.out.val
    ⟨.num z,u.cost+v.cost+price u.out.val v.out.val z⟩
  | .branch test yes no,x =>
    let u := test.run t x
    let v := if u.out.val = 0 then no.run t x else yes.run t x
    ⟨v.out,u.cost+v.cost+(u.out.val.size+1)⟩
  | .empty,_ => ⟨.tape [],1⟩
  | .single a,x =>
    let u := a.run t x
    ⟨.tape [u.out],u.cost+1⟩
  | .append a b,x =>
    let u := a.run t x
    let v := b.run t x
    ⟨.tape (u.out.list ++ v.out.list),u.cost+v.cost+(u.out.list.length+1)⟩
  | .rev a,x =>
    let u := a.run t x
    ⟨.tape u.out.list.reverse,u.cost+(u.out.list.length+1)⟩
  | .range n body,x =>
    let u := n.run t x
    let v := scan (List.finRange u.out.val) fun i => body.run t (.pair x (.num i.val))
    ⟨v.out,u.cost+v.cost+((u.out.val+1)*(u.out.val.size+1))⟩
  | .walk items body,x =>
    let u := items.run t x
    let v := scan u.out.list fun y => body.run t (.pair x y)
    ⟨v.out,u.cost+v.cost+1⟩
  | .loop n start step,x =>
    let u := n.run t x
    let v := iterate (fun i y => step.run t (.pair x (.pair (.num i) y))) (start.run t x) u.out.val
    ⟨v.out,u.cost+v.cost+(u.out.val.size+1)⟩

end UnitaryQFT.Preprocessing.Wired.Printer
