import UnitaryQFT.Gather.Pair

/-! Return each reply to the request that generated it. Only the ranks within one request have a prescribed order. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D T : Type} {m n b a d i k p w g : ℕ}
  {x : Data m p A} {y : Data n p A} {z : Data k p A}

variable [Reg A] [Reg B] (r : Reducer B) (c : Machine) (l : Codec A a) (u : Codec B b)


def returnTo (x : Data m p A) (back : (Fin n → B) → Fin (c.size (2^k)) → B)
    (t : Fin n → B) :=
  trim r x.1 (answers c u (2^k) x (back t))

def collect (p : ℕ) : (k : ℕ) → {m : ℕ} → Data m p A →
    (Fin (c.size (2^k)) → B) → Fin m → B
  | 0,_,x,t => trim r (oddRows x).1 (answers c u 1 (oddRows x) t)
  | k+1,_,x,t =>
    let sub := compact c l (2^k) (downs x)
    let w := combine x (produce c l p k sub)
    let result := answers c u (2^(k+1)) w t
    combineBack r x (returnTo r c u (k:=k) (downs x) (collect p k sub)) result

theorem collected (k : ℕ) (x : Data m p A) (h : total x ≤ 2^k) :
    Tracks r x (produce c l p k x) (collect r c l u p k x) := by
  induction k generalizing m with
  | zero =>
    have hv : (support (oddRows x).1).card ≤ 1 := (Copies.card (leaf h)).le.trans h
    have hr := after (single r h) (delivered c ((Codec.plain p).prod l) u 1 _ hv)
      (size_pos c 0)
    exact hr
  | succ k ih =>
    let sub := compact c l (2^k) (downs x)
    have hv : Copies (downs x) (produce c l p k sub) := by
      intro T _ f
      rw [Replicate.correct c l k sub (sub_count c l h) f]
      exact ordered_compress _ _ _ (enough h) _
    have ht := before (delivered c ((Codec.plain p).prod l) u (2^k) (downs x)
      (enough h)) (size_pos c k) (ih sub (sub_count c l h))
    have hr := after (paired r ht) (delivered c ((Codec.plain p).prod l) u (2^(k+1)) _
      ((combine_size hv).le.trans h)) (size_pos c (k+1))
    exact hr

end Gather

end UnitaryQFT.Preprocessing.Wired
