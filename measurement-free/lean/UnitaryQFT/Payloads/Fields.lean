import UnitaryQFT.Payloads.Case

/-! The sign circuit receives the support, the two auxiliary subsets and one bit of each random word. -/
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


def inputs (x : Case J O K a n k s) : Fields J K :=
  (positions e x,marks e x,masks e x,selectBits (oneHot s x.1.2.1,x.2.2.2))

def fieldsBudget (a j h s : ℕ) :=
  6*j+12*h+7*(a+h*s)+(7*a+s*(9*(68100*(a+1))+8)+7*(h*s)+h*(316000*(s+1)))

def feed (j : Index J) (q : Index K) : Code (inputs (O:=O) (a:=a) (s:=s) e)
    (fieldsBudget a j.count q.count s) := by
  let c := (readLevel q a s).pre (u:=fun x : Case J O K a n k s => (x.1.2.1,x.2.2.2))
    (r:=Sum.elim (fun p => .inr (.inl (.inr (.inl p)))) (fun p => .inr (.inr (.inr (.inr p)))))
    (by rintro x (p|p) <;> rfl) (joinOrder (wordOrder a) (q.bits s))
  let p := columnCode (a:=a) (s:=s) (O:=O) e j Sum.inl
  let u := columnCode (a:=a) (s:=s) (O:=O) e q (fun i => Sum.inr (.inr (.inl i)))
  let v := columnCode (a:=a) (s:=s) (O:=O) e q (fun i => Sum.inr (.inr (.inr i)))
  exact (p.both (u.both (v.both c))).weaken (by unfold fieldsBudget; omega)

def switches (E : Matrix K J ℤ) (x : Case J O K a n k s) :=
  (rejected x,enabled x && neg E (inputs e x))

def signBudget (a j h s d : ℕ) :=
  71+((34000*(a+1)+7*a+90)+
    ((j+(h+(h+h)))+fieldsBudget a j h s+(14*j+266*d+2043*h+34))+39)

def switchBits (j : Index J) (q : Index K) {E : Matrix K J ℤ} {net : Net J K}
    (hc : net.Prints E d) :
    Code (switches (O:=O) (a:=a) (s:=s) e E) (signBudget a j.count q.count s d) :=
  rejectCode.both (enableCode.meet ((feed e j q).thenDo (fieldOrder j q) (signCode j q hc)))

end Payloads

end UnitaryQFT.Preprocessing.Wired
