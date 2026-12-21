import UnitaryQFT.Arguments.Selector

/-! One network represents the two matrix blocks side by side. Its transpose produces both arrays of shifts. -/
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

def component (i : Index I) (j : Index J) (s : ℕ) (c : Net (I ⊕ I) J)
    (p : Plan A (V J s)) (v : I → I ⊕ I) : Plan A (V I s) :=
  (p.chain (j.bits s) (c.back s)).chain ((i.sum i).bits s)
    (Plan.fromRead (i.bits s) (fun k => .inr (v k.1,k.2)))

variable {G H : Matrix J I ℤ} {c : Net (I ⊕ I) J}
  {p : Plan A (V J s)} {x : A → V J s}

theorem Valid.component (hp : Valid s p x n) (hc : c.Prints (encoder G H) a)
    (i : Index I) (j : Index J) (v : I → I ⊕ I) :
    Valid s (Arguments.component i j s c p v)
      (fun z => Sum.elim (applyWords Gᵀ (x z)) (applyWords Hᵀ (x z)) ∘ v)
      (8*i.count+j.count+n+133*a) := by
  have he := (hp.next (back hc s) (j.bits s)).next
    (copied (reads_remap v (Word s)) (i.bits s)) ((i.sum i).bits s)
  simp only [apply_transpose] at he
  exact he.mono (by simp only [Index.sum]; omega)

def combined (i : Index I) (s : ℕ) (c : Net (I ⊕ I) J)
    (p q : Plan A (V I s)) : Plan A (V J s) :=
  ((p.pair q).chain (joinOrder (i.bits s) (i.bits s))
    (Plan.fromRead ((i.sum i).bits s)
      (fun z => Sum.elim (fun l => .inr (.inl (l,z.2))) (fun l => .inr (.inr (l,z.2))) z.1))).chain ((i.sum i).bits s) (c.go s)

theorem Valid.join {p q : Plan A (V I s)} {x y : A → V I s}
    (hp : Valid s p x n) (hq : Valid s q y m)
    (hc : c.Prints (encoder G H) a) (i : Index I) :
    Valid s (combined i s c p q)
      (fun z => applyWords G (x z) + applyWords H (y z))
      (16*i.count+n+m+133*a) := by
  have he := ((hp.pair hq).chain (copied (reads_glue I I (Word s)) ((i.sum i).bits s))
    (joinOrder (i.bits s) (i.bits s))
    (show i.count*s+i.count*s ≤ (2*i.count)*(s+1) by nlinarith)).next
      (direct hc s) ((i.sum i).bits s)
  simp only [apply_join] at he
  exact he.mono (by simp only [Index.sum]; omega)

end Arguments

end UnitaryQFT.Preprocessing.Wired
