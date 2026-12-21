import UnitaryQFT.Arguments.Inputs
import UnitaryQFT.Wired.Batch

/-! Compute the three pairs of arrays, apply the phase circuits, then reverse the computation. On each basis input the ideal phase factors out before any averaging. -/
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
variable {G H : Matrix J I ℤ} {C P : Matrix O J ℤ} {E : Matrix K J ℤ}
  {g : Net (I ⊕ I) J} {c t : Net J O} {e : Net J K} {l : ℕ}

def pairOrder (i : Index I) (s : ℕ) :
    Pos (Input I s) ≃ Fin (i.count*s+i.count*s) := joinOrder (i.bits s) (i.bits s)

def outputOrder (i : Index I) (j : Index J) (k : Index K) (s : ℕ) :
    Pos (Outputs I J K s) ≃ Fin (i.count*s+i.count*s+(j.count*s+j.count*s)+
      (k.count*s+k.count*s)) :=
  joinOrder (joinOrder (pairOrder i s) (pairOrder j s)) (pairOrder k s)

def phase (i : Index I) (j : Index J) (o : Index O) (k : Index K)
    (s l : ℕ) (g : Net (I ⊕ I) J) (c t : Net J O) (e : Net J K)
    (u : Circuit (Shift s)) : Circuit (RandomSource I J O K s l) :=
  (inputs i j o k s l g c t e).use (outputOrder i j k s) (layers i.name j.name k.name u)

variable {u : Circuit (Shift s)} {f : Pair s → ℂ}
  (i : Index I) (j : Index J) (o : Index O) (k : Index K)
  (hg : g.Prints (encoder G H) a) (hc : c.Prints C b)
  (ht : t.Prints P d) (he : e.Prints E n)

include hg hc ht he

theorem phase_has (hu : Has u (diagonal f)) (l : ℕ) :
    Has (phase i j o k s l g c t e u)
      (diagonal fun z => localProduct f (selected G H C P E z)) :=
  (inputs_valid i j o k s l hg hc ht he).computes.diag
    (layers_has hu i.name j.name k.name) _

theorem phase_ideal (hu : Has u (diagonal (Batch.localGate f))) (l : ℕ) :
    Has (phase i j o k s (l+1) g c t e u)
      (diagonal fun z => ideal z.1.1.1 * localProduct f (selected G H C P E z)) := by
  simpa only [selected_product] using phase_has i j o k hg hc ht he hu (l+1)

theorem phase_size (hu : Size u (m*(s+1))) (l : ℕ) :
    Size (phase i j o k s l g c t e u)
      ((27100+m)*(i.count+j.count+o.count+k.count+a+b+d+n)*(s+1)) := by
  apply (Plan.use_size (inputs_valid i j o k s l hg hc ht he).cost
    (layers_size hu i.name j.name k.name) (outputOrder i j k s)).mono
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  ring_nf
  omega

end Arguments

end UnitaryQFT.Preprocessing.Wired
