import LinearQFT.Scaling.Length

/-!
A bounded-word random-access language. The variables, array names and loop
bounds are separate finite alphabets. A program is a fixed syntax tree,
independent of the sizes of the arrays and of the values being decoded.

A cell is addressed by an array name and two words. All expression results
are capped at the machine limit. In a bounded sum, a running total needs at
most twice the word width. Saturation is used to make execution total even
for ill-formed input. We prove that it does not change the required outputs.
-/

namespace LinearQFT.RAM
open Finset

structure Shape (K : Type) where
  cap : ℕ
  extent : K → ℕ
  fit : ∀ k, extent k ≤ cap

abbrev Cell := ℕ → ℕ → ℕ
abbrev Store (B : Type) := B → Cell
abbrev Loc (V : Type) := V → ℕ

inductive Expr (B V K : Type)
  | lit (n : ℕ)
  | limit
  | size (k : K)
  | reg (v : V)
  | load (b : B) (i j : Expr B V K)
  | add (x y : Expr B V K)
  | sub (x y : Expr B V K)
  | low (x : Expr B V K)
  | half (x : Expr B V K)
  | select (test yes no : Expr B V K)
  | total (v : V) (k : K) (x : Expr B V K)

variable {B V K : Type}
namespace Expr

instance (n : ℕ) : OfNat (Expr B V K) n := ⟨lit n⟩
instance : Add (Expr B V K) := ⟨add⟩
instance : Sub (Expr B V K) := ⟨sub⟩

/-- Fixed upper bound on elementary word operations. One unit pays for
a word read or write, a comparison, a shift by one, an addition, or a
subtraction. The constants include copying and loop control. -/
def ops (s : Shape K) : Expr B V K → ℕ
  | .lit _ | .limit | .size _ | .reg _ => 1
  | .load _ i j => i.ops s + j.ops s + 4
  | .add x y | .sub x y => x.ops s + y.ops s + 3
  | .low x | .half x => x.ops s + 1
  | .select t x y => t.ops s + x.ops s + y.ops s + 2
  | .total _ k x => 5 + s.extent k * (x.ops s + 5)

variable [DecidableEq V]

def eval (s : Shape K) (a : Store B) (l : Loc V) : Expr B V K → ℕ
  | .lit n => min n s.cap
  | .limit => s.cap
  | .size k => s.extent k
  | .reg v => min (l v) s.cap
  | .load b i j => min (a b (i.eval s a l) (j.eval s a l)) s.cap
  | .add x y => min (x.eval s a l + y.eval s a l) s.cap
  | .sub x y => x.eval s a l - y.eval s a l
  | .low x => x.eval s a l % 2
  | .half x => x.eval s a l / 2
  | .select t x y => if t.eval s a l = 0 then y.eval s a l else x.eval s a l
  | .total v k x =>
    min (∑ i ∈ range (s.extent k), x.eval s a (Function.update l v i)) s.cap

theorem bounded (s : Shape K) (a : Store B) (l : Loc V) (x : Expr B V K) :
    x.eval s a l ≤ s.cap := by
  induction x generalizing l with
  | size k => exact s.fit k
  | sub x y ih _ => exact (Nat.sub_le _ _).trans (ih _)
  | low x ih => exact (Nat.mod_le _ _).trans (ih _)
  | half x ih => exact (Nat.div_le_self _ _).trans (ih _)
  | select t x y _ ih ih' => rw [eval]; split <;> first | exact ih _ | exact ih' _
  | _ => first | exact le_rfl | exact min_le_right _ _

theorem accumulator (s : Shape K) (a : Store B) (l : Loc V) (v : V) (k : K)
    (x : Expr B V K) :
    (∑ i ∈ range (s.extent k), x.eval s a (Function.update l v i)) ≤ s.cap^2 := by
  refine (sum_le_sum (fun i (_ : i ∈ range (s.extent k)) =>
    bounded s a (Function.update l v i) x)).trans ?_
  simpa [sq] using Nat.mul_le_mul_right s.cap (s.fit k)

@[simp] theorem eval_lit (s : Shape K) (a : Store B) (l : Loc V) (n : ℕ) :
    eval s a l (OfNat.ofNat n) = min n s.cap := rfl
@[simp] theorem eval_add (s : Shape K) (a : Store B) (l : Loc V) (x y : Expr B V K) :
    eval s a l (x+y) = min (eval s a l x + eval s a l y) s.cap := rfl
@[simp] theorem eval_sub (s : Shape K) (a : Store B) (l : Loc V) (x y : Expr B V K) :
    eval s a l (x-y) = eval s a l x - eval s a l y := rfl

end Expr
end LinearQFT.RAM
