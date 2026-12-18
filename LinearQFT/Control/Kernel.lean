import LinearQFT.Control.Address

/-!
Straight-line instructions, conditional branches and bounded loops.
The reverse compiler reverses the order of instructions and loop
indices statically. It never has to store an instruction history.
-/

namespace LinearQFT.Control
open Assembly

inductive OpCode
  | had (i : Locator)
  | flip (i : Locator)
  | phase (i : Locator) (p z : Term)
  | cnot (i j : Locator)
  | reset (i : Locator)
  | inverse (op : OpCode)
deriving Repr

def OpCode.eval (s : State) : OpCode → Pulse
  | .had i => .H (i.eval s)
  | .flip i => .X (i.eval s)
  | .phase i p z => .rotate (i.eval s) (min (p.eval s) s.width) (z.eval s)
  | .cnot i j => .cx (i.eval s) (j.eval s)
  | .reset i => .reset (i.eval s)
  | .inverse op => (op.eval s).back

def OpCode.weight : OpCode → ℕ
  | .had i | .flip i | .reset i => i.weight+1
  | .phase i p z => i.weight+p.weight+z.weight+2
  | .cnot i j => i.weight+j.weight+1
  | .inverse op => op.weight+3

inductive Kernel
  | skip
  | emit (op : OpCode)
  | seq (a b : Kernel)
  | test (v : Term) (yes no : Kernel)
  | forEach (n : Term) (down : Bool) (body : Kernel)
deriving Repr

namespace Kernel

def indices (n : ℕ) (down : Bool) : List (Fin n) :=
  if down then (List.finRange n).reverse else List.finRange n

theorem indices_rev (n : ℕ) (d : Bool) : indices n (!d) = (indices n d).reverse := by
  cases d <;> simp [indices]

def eval (s : State) : Kernel → Tape
  | .skip => []
  | .emit op => [op.eval s]
  | .seq a b => a.eval s ++ b.eval s
  | .test v a b => if v.eval s = 0 then b.eval s else a.eval s
  | .forEach n d k => (indices (n.eval s) d).flatMap (fun i : Fin (n.eval s) => k.eval (s.bind i))

def steps (s : State) : Kernel → ℕ
  | .skip => 1
  | .emit op => op.weight + 1
  | .seq a b => a.steps s + b.steps s + 1
  | .test v a b => (if v.eval s = 0 then b.steps s else a.steps s) + v.weight + 1
  | .forEach n _ k => (∑ i : Fin (n.eval s), (k.steps (s.bind i) + 2)) + n.weight + 1

def rev : Kernel → Kernel
  | .skip => .skip
  | .emit op => .emit (.inverse op)
  | .seq a b => .seq b.rev a.rev
  | .test v a b => .test v a.rev b.rev
  | .forEach n d k => .forEach n (!d) k.rev

theorem undo_loop {I : Type} (l : List I) (f : I → Tape) :
    undo (l.flatMap f) = l.reverse.flatMap (fun i => undo (f i)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,undo_append,ih,
      List.reverse_cons,List.flatMap_append,List.flatMap_nil,List.append_nil]

theorem rev_eval (k : Kernel) (s : State) : k.rev.eval s = undo (k.eval s) := by
  induction k generalizing s with
  | skip | emit => rfl
  | seq a b ha hb => simp only [rev,eval,undo_append,ha,hb]
  | test v a b ha hb => simp only [rev,eval,ha,hb]; split <;> rfl
  | forEach n d k ih => simp only [rev,eval,indices_rev,undo_loop,ih]

theorem rev_steps (k : Kernel) (s : State) : k.rev.steps s ≤ 4*k.steps s := by
  induction k generalizing s with
  | skip => simp [rev,steps]
  | emit => simp only [rev,steps,OpCode.weight]; omega
  | seq a b ha hb => simp only [rev,steps]; specialize ha s; specialize hb s; omega
  | test v a b ha hb =>
    simp only [rev,steps]
    specialize ha s; specialize hb s; split <;> omega
  | forEach n d k ih =>
    simp only [rev,steps]
    rw [mul_add,mul_add,Finset.mul_sum]
    exact Nat.add_le_add (Nat.add_le_add
      (Finset.sum_le_sum (fun i _ => by specialize ih (s.bind i); omega))
      (by omega)) (by omega)

end Kernel
end LinearQFT.Control
