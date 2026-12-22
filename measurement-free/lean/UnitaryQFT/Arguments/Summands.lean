import UnitaryQFT.Arguments.TwoBlocks

/-! Build the arguments of all three phase layers. We use the shifted second array and the original first array in the last application of the joint encoder. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

variable {A I J O K : Type} [Reg A] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
  {s n m a b d : ℕ}

def evaluate (i : Index I) (j : Index J) (o : Index O) (k : Index K)
    (s : ℕ) (g : Net (I ⊕ I) J) (c t : Net J O) (e : Net J K)
    (x y : Plan A (V I s)) (r : Plan A (V J s)) (w : Read A (O → Bool))
    (z : Plan A (V K s)) : Plan A (Outputs I J K s) :=
  let u := sumPlan i s x (component i j s g r Sum.inl)
  let v := sumPlan i s y (component i j s g r Sum.inr)
  let h := sumPlan j s (combined i s g v x) (antisymmetric j o s c t w r)
  let last := sumPlan j s h (z.chain (k.bits s) (e.back s))
  let neg := negPlan j s r
  let compensation := negPlan k s (neg.chain (j.bits s) (e.go s))
  ((u.pair v).pair (neg.pair last)).pair (z.pair compensation)

variable {G H : Matrix J I ℤ} {C P : Matrix O J ℤ} {E : Matrix K J ℤ}
  {g : Net (I ⊕ I) J} {c t : Net J O} {e : Net J K}

theorem evaluate_has (i : Index I) (j : Index J) (o : Index O) (k : Index K)
    (hg : g.Prints (encoder G H) a) (hc : c.Prints C b)
    (ht : t.Prints P d) (he : e.Prints E n)
    {x y : Plan A (V I s)} {r : Plan A (V J s)} {w : Read A (O → Bool)}
    {z : Plan A (V K s)}
    {X Y : A → V I s} {R : A → V J s} {W : A → O → Bool} {Z : A → V K s}
    (hx : Valid s x X (6*i.count)) (hy : Valid s y Y (6*i.count))
    (hr : Valid s r R (6*j.count)) (hw : Reads w W) (hz : Valid s z Z (6*k.count)) :
    Valid s (evaluate i j o k s g c t e x y r w z)
      (fun q => (((X q + applyWords Gᵀ (R q),Y q + applyWords Hᵀ (R q)),
        (-R q, applyWords G (Y q + applyWords Hᵀ (R q)) + applyWords H (X q) +
          applyWords (randomMap C P (W q) - (randomMap C P (W q))ᵀ) (R q) +
          applyWords Eᵀ (Z q))),(Z q, -applyWords E (-R q))))
      (3000*(i.count+j.count+o.count+k.count+a+b+d+n)) := by
  have hu := hx.add (hr.component hg i j Sum.inl) i
  have hv := hy.add (hr.component hg i j Sum.inr) i
  have hh := (hv.join hx hg i).add (hr.skew hw hc ht j o) j
  have hl := hh.add (hz.next (back he s) (k.bits s)) j
  have hn := hr.neg j
  have hd := (hn.next (direct he s) (j.bits s)).neg k
  exact (((hu.pair hv).pair (hn.pair hl)).pair (hz.pair hd)).mono (by omega)

end Arguments

end UnitaryQFT.Preprocessing.Wired
