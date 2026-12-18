import LinearQFT.RAM.Expression

/-!
Straight-line instructions, branches and bounded loops. A row is filled
from a snapshot. It can be implemented with a temporary row, computing
one entry at a time and copying back the result. A local register binding
lasts only for the execution of its body.
-/

namespace LinearQFT.RAM

inductive Cmd (B V K : Type)
  | idle
  | put (b : B) (i j x : Expr B V K)
  | fill (b : B) (i offset count : Expr B V K) (v : V) (k : K) (x : Expr B V K)
  | seq (x y : Cmd B V K)
  | branch (test : Expr B V K) (yes no : Cmd B V K)
  | localReg (v : V) (x : Expr B V K) (body : Cmd B V K)
  | loop (v : V) (k : K) (body : Cmd B V K)

variable {B V K : Type}
namespace Cmd

scoped infixr:60 " ▷ " => Cmd.seq

def tab (b : B) (i : Expr B V K) (v : V) (k : K) (x : Expr B V K) : Cmd B V K :=
  .fill b i 0 (.size k) v k x

def ops (s : Shape K) : Cmd B V K → ℕ
  | .idle => 1
  | .put _ i j x => i.ops s + j.ops s + x.ops s + 4
  | .fill _ i j n _ k x =>
    i.ops s + j.ops s + n.ops s + 8 + s.extent k * (x.ops s + 12)
  | .seq x y => x.ops s + y.ops s
  | .branch t x y => t.ops s + x.ops s + y.ops s + 2
  | .localReg _ x body => x.ops s + body.ops s + 2
  | .loop _ k body => 3 + s.extent k * (body.ops s + 4)

/-- The notation is in bit operations in the random-access model.
The constant allows for the two coordinates, a double-width sum register,
and the elementary single-bit steps of comparison and arithmetic. -/
def bitOps (s : Shape K) (c : Cmd B V K) : ℕ := c.ops s * (64 * bits s.cap)

def patch (old : ℕ → ℕ) (off n : ℕ) (x : ℕ → ℕ) (j : ℕ) : ℕ :=
  if off ≤ j ∧ j < off + n then x (j - off) else old j

def iter (f : ℕ → Store B → Store B) (a : Store B) : ℕ → Store B
  | 0 => a
  | n+1 => f n (iter f a n)

theorem iter_spec (f : ℕ → Store B → Store B) (a : Store B) (n : ℕ)
    (I : ℕ → Store B → Prop) (h : I 0 a)
    (step : ∀ i t, i < n → I i t → I (i+1) (f i t)) : I n (iter f a n) := by
  induction n with
  | zero => exact h
  | succ k ih => exact step k _ (by omega) (ih fun i t hi => step i t (by omega))

variable [DecidableEq V] [DecidableEq B]

def write (a : Store B) (b : B) (i : ℕ) (x : ℕ → ℕ) : Store B :=
  Function.update a b (Function.update (a b) i x)

def exec (s : Shape K) (l : Loc V) (a : Store B) : Cmd B V K → Store B
  | .idle => a
  | .put b i j x =>
    let r := i.eval s a l
    write a b r (Function.update (a b r) (j.eval s a l) (x.eval s a l))
  | .fill b i off n v k x =>
    let r := i.eval s a l
    write a b r (patch (a b r) (off.eval s a l) (min (n.eval s a l) (s.extent k))
      (fun j => x.eval s a (Function.update l v j)))
  | .seq x y => y.exec s l (x.exec s l a)
  | .branch t x y => if t.eval s a l = 0 then y.exec s l a else x.exec s l a
  | .localReg v x body => body.exec s (Function.update l v (x.eval s a l)) a
  | .loop v k body => iter (fun i t => body.exec s (Function.update l v i) t) a (s.extent k)

@[simp] theorem write_here (a : Store B) (b : B) (i : ℕ) (x : ℕ → ℕ) :
    write a b i x b i = x := by simp [write]

@[simp] theorem write_other (a : Store B) {b b' : B} (i : ℕ) (x : ℕ → ℕ) (hne : b' ≠ b) :
    write a b i x b' = a b' := by simp [write, hne]

@[simp] theorem write_row (a : Store B) (b : B) {i j : ℕ} (x : ℕ → ℕ) (hne : j ≠ i) :
    write a b i x b j = a b j := by simp [write, hne]

theorem tab_exec (s : Shape K) (l : Loc V) (a : Store B) (b : B) (i : Expr B V K)
    (v : V) (k : K) (x : Expr B V K) :
    exec s l a (tab b i v k x) = write a b (i.eval s a l)
      (fun j => if j < s.extent k then x.eval s a (Function.update l v j)
                else a b (i.eval s a l) j) := by
  simp only [tab, exec, Expr.eval, min_self]
  congr 1
  funext j
  simp [patch]

theorem loop_spec {s : Shape K} {l : Loc V} {a : Store B} {v : V} {k : K}
    {body : Cmd B V K} (I : ℕ → Store B → Prop) (h : I 0 a)
    (step : ∀ i t, i < s.extent k → I i t →
      I (i+1) (body.exec s (Function.update l v i) t)) :
    I (s.extent k) (exec s l a (.loop v k body)) :=
  iter_spec _ _ _ I h step

end Cmd
end LinearQFT.RAM
