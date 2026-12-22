import UnitaryQFT.Payloads.Averaging

/-! Compute a selection while retaining the other random bits, then compute the sign and the arguments from that selection. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Payloads

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l k t q : ℕ}

variable (e : Cell J J K ↪ Fin n × Fin k)


def initialWidth (a n k m : ℕ) := 2+(a+(n*(1+k)+m))
def randomOrder (j : Index J) (o : Index O) (q : Index K) (a n k m s : ℕ) :=
  joinOrder (Code.rawOrder a n k m) (shiftOrder j o q s)

def loadBudget (a n k m j o h s b d l : ℕ) :=
  (2+(a+n*k)+(o+(j*s+h*s)))+
    (initialWidth a n k m+6*initialWidth a n k m+l+6*(o+(j*s+h*s)))+
    budget a j o h s b d

def load (j : Index J) (o : Index O) (q : Index K)
    {t : ℕ} {rows : Finset J → Finset J}
    (p : Code (selector (a:=a) (m:=m) e s t rows) l)
    {E : Matrix K J ℤ} {net : Net J K} (hp : net.Prints E d)
    {change : Change J O} (hc : Code (applyChange change) b) :
    Code (emit (a:=a) (m:=m) e s t rows E change) (loadBudget a n k m j.count o.count q.count s b d l) := by
  let w := Code.rawOrder a n k m
  let v := shiftOrder j o q s
  let f := Code.read (f:=fun u : Source J O K a n k m s => u.1)
    (r:=fun j => .inr (.inl j)) (fun _ _ => rfl) w
  let g := Code.read (f:=fun u : Source J O K a n k m s => u.2)
    (r:=fun j => .inr (.inr j)) (fun _ _ => rfl) v
  let y := write (s:=s) (a:=a) e j o q hp hc
  let z := caseOrder j o q a n k s
  exact ⟨((f.plan.chain w p.plan).pair g.plan).chain z y.plan,
    ((f.correct.chain p.correct w).pair g.correct).chain y.correct z,
    ((f.cost.chain p.cost w).pair g.cost).chain y.cost z⟩

end Payloads

end UnitaryQFT.Preprocessing.Wired
