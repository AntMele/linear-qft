import UnitaryQFT.BitPlans.Quantify
import UnitaryQFT.Encoding.GroupBitsValidity

/-! The four fields are read from the same panel and use counters of a common width. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

open Encoding.Sparse
variable {J R K : Type} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] [DecidableEq R] [DecidableEq K] {t : ℕ}


def fieldBound (a d u v z : ℕ) := 200000*(a+1) + 200000*(u+v+z+1)*(d+1)

@[inline] def fields (j : Index J) (r : Index R) (q : Index K) (s t d : ℕ)
    {w : A → Word a} {l : A → J → Bool} {p o : A → R → Bool} {u v : A → K → Bool}
    {rw : Read A (Word a)} {rl : Read A (J → Bool)} {rp ro : Read A (R → Bool)}
    {ru rv : Read A (K → Bool)}
    (hw : Reads rw w) (hl : Reads rl l) (hp : Reads rp p)
    (ho : Reads ro o) (hu : Reads ru u) (hv : Reads rv v)
    (hj : j.count < 2 ^ d) (hr : r.count < 2 ^ d) (hq : q.count < 2 ^ d) :
    Code (fun x => fieldTest s t (w x) (l x) (p x) (o x) (u x) (v x))
      (fieldBound a d j.count r.count q.count) := by
  let c := ((ltConst a s).pre hw (wordOrder a)).same
    (v:=fun x => !decide (s ≤ (w x).val)) (by intro x; apply Bool.eq_iff_iff.mpr; simp)
  let c₁ := c.meet (small j d 0 hl hj).inv
  let c₂ := c₁.meet (small j d t hl hj)
  let c₃ := c₂.meet (subset r hp ho)
  let c₄ := c₃.meet (small r d t hp hr)
  let c₅ := c₄.meet (small q d t hu hq)
  refine (c₅.meet (subset q hv hu)).weaken ?_
  unfold fieldBound
  ring_nf
  omega

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
