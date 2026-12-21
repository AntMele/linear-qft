import UnitaryQFT.Arguments.Budget

/-! First apply the forward encoder, retain the selected rows, and apply the other encoder in reverse. Interchanging the encoders gives the transpose. -/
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

def switches (e : Index O) : Pos (O → Bool) ≃ Fin e.count :=
  (Equiv.prodPUnit O).trans e.name.symm

def selectRows (e : Index O) (s : ℕ) (u : Read A (O → Bool)) (p : Plan A (V O s)) :
    Plan A (V O s) :=
  ((Plan.fromRead (switches e) u).pair p).chain
    (joinOrder (switches e) (e.bits s)) (retain e s)

theorem Valid.retain {p : Plan A (V O s)} {x : A → V O s}
    {u : Read A (O → Bool)} {w : A → O → Bool}
    (hp : Valid s p x n) (hu : Reads u w) (e : Index O) :
    Valid s (selectRows e s u p) (fun z => mask (w z) (x z)) (n+44*e.count) := by
  refine ⟨((Plan.read_has hu (switches e)).pair hp.computes).chain (retain_has e s) _,?_⟩
  apply (((Plan.read_cost (switches e) u).pair hp.cost).chain
    (retain_cost e s) (joinOrder (switches e) (e.bits s))).mono
  nlinarith

def mixRows (j : Index J) (o : Index O) (s : ℕ) (c t : Net J O)
    (u : Read A (O → Bool)) (p : Plan A (V J s)) : Plan A (V J s) :=
  (selectRows o s u (p.chain (j.bits s) (c.go s))).chain (o.bits s) (t.back s)

variable {c t : Net J O} {C P : Matrix O J ℤ} {u : Read A (O → Bool)} {w : A → O → Bool}
  {p : Plan A (V J s)} {x : A → V J s}

theorem Valid.mix (hp : Valid s p x n) (hu : Reads u w)
    (hc : c.Prints C a) (ht : t.Prints P b) (j : Index J) (o : Index O) :
    Valid s (mixRows j o s c t u p) (fun z => applyWords (randomMap C P (w z)) (x z))
      (o.count+(j.count+n+133*a+44*o.count)+133*b) := by
  simp only [random_apply]
  exact ((hp.next (direct hc s) (j.bits s)).retain hu o).next (back ht s) (o.bits s)

def antisymmetric (j : Index J) (o : Index O) (s : ℕ) (c t : Net J O)
    (u : Read A (O → Bool)) (p : Plan A (V J s)) : Plan A (V J s) :=
  sumPlan j s (mixRows j o s c t u p) (negPlan j s (mixRows j o s t c u p))

theorem Valid.skew (hp : Valid s p x n) (hu : Reads u w)
    (hc : c.Prints C a) (ht : t.Prints P b) (j : Index J) (o : Index O) :
    Valid s (antisymmetric j o s c t u p)
      (fun z => applyWords (randomMap C P (w z) - (randomMap C P (w z))ᵀ) (x z))
      (2*n+266*(a+b)+872*j.count+90*o.count) := by
  simp only [apply_skew]
  simp only [random_transpose]
  exact ((hp.mix hu hc ht j o).add ((hp.mix hu ht hc j o).neg j) j).mono (by omega)

end Arguments

end UnitaryQFT.Preprocessing.Wired
