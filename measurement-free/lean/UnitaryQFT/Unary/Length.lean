import UnitaryQFT.Unary.Check

/-! Use only additions of short words to compute the length of the random prefix. The circuit never multiplies two input words. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Unary

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u r a K P : ℕ}


open Sampling Reciprocal

def scale (b n : ℕ) : Code (fun z : Word b => (n:Word b)*z)
    (n*(133*b+1)+7*b) := by
  let r (_ : Fin n) : Read (Word b) (Word b) := Sum.inr
  let g := sumRead (Index.fin n) (r:=r) (v:=fun _ => id) (fun _ _ _ => rfl)
  exact g.same (fun z => by simp)

abbrev Three (b : ℕ) := Word b × Word b × Word b

def length (p : ℕ) (x : Three b) :=
  ((32*p:ℕ):Word b)*x.2.1 + x.2.2 -
    (((p+6:ℕ):Word b) + ((2*p:ℕ):Word b)*x.1 + ((p+2:ℕ):Word b)*x.2.1)

def size (p b : ℕ) := 9000*(p+1)*(b+1)

def lengthCode (p b : ℕ) : Code (length (b:=b) p) (size p b) := by
  let e := wordOrder b
  let i := (scale b (2*p)).pre (u:=@Prod.fst (Word b) (Word b × Word b))
    (r:=fun j => Sum.inr (Sum.inl j)) (fun _ _ => rfl) e
  let f (n : ℕ) := (scale b n).pre (u:=fun z : Three b => z.2.1)
    (r:=fun j => Sum.inr (Sum.inr (Sum.inl j))) (fun _ _ => rfl) e
  let h := Code.read (f:=fun z : Three b => z.2.2)
    (r:=fun j => Sum.inr (Sum.inr (Sum.inr j))) (fun _ _ => rfl) e
  let j := ((number (p+6) b (Three b)).plus i).plus (f (p+2))
  refine (((f (32*p)).plus h).minus j).weaken ?_
  unfold size
  ring_nf
  omega

theorem length_ok (hp : 0 < p) (hk : 0 < k) (hn : k ≤ n) (hK : K*p ≤ 2*2^p)
    (hu : n ≤ K) (hh : v ≤ 2^p) :
    (length (b:=7+p) p (k,n,v)).val = needed p k n v := by
  have hw : length (b:=7+p) p (k,n,v) = ↑(needed p k n v) := by
    rw [length,sub_eq_iff_eq_add]
    have he := congrArg (Nat.cast : ℕ → Word (7+p)) (enough hp hk hn v)
    unfold coins amount at he
    push_cast at he ⊢
    linear_combination -he
  rw [hw,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (sufficient hK hu hh)

end Unary

end UnitaryQFT.Preprocessing.Wired
