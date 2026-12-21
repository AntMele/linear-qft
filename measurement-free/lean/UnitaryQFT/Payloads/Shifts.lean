import UnitaryQFT.Payloads.Fields

/-! In the main term the mask stays unchanged and the auxiliary argument is zero. In a correction the row circuit and the alignment circuit supply the two modified arguments. -/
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


def rowInput (x : Case J O K a n k s) : Rows K s :=
  (enabled x,kept s x.1.2.1,masks e x,x.2.2.2)

noncomputable def third (x : Case J O K a n k s) := keepRows (rowInput e x)

def extraBudget (a h s : ℕ) :=
  1+(s+(h+h*s))+(34000*(a+1)+7*a+90+
    ((7*a+s*(9*(34000*(a+1)+20)+7))+(6*h+6*(h*s))))+1463*(h*s)

def shifted (q : Index K) : Code (third (a:=a) (s:=s) (O:=O) e)
    (extraBudget a q.count s) := by
  let c := (keepCode s a).pre (u:=fun x : Case J O K a n k s => x.1.2.1)
    (r:=fun p => .inr (.inl (.inr (.inl p)))) (fun _ _ => rfl) (wordOrder a)
  let d := columnCode (a:=a) (s:=s) (O:=O) e q (fun i => Sum.inr (.inr (.inr i)))
  let t := Code.read (f:=fun x : Case J O K a n k s => x.2.2.2)
    (r:=fun p => .inr (.inr (.inr (.inr p)))) (fun _ _ => rfl) (q.bits s)
  let a₁ := enableCode.both (c.both (d.both t))
  let a₂ := maskCode q s
  exact ⟨a₁.plan.chain (rowOrder q s) a₂.plan,
    a₁.correct.chain a₂.correct (rowOrder q s),a₁.cost.chain a₂.cost (rowOrder q s)⟩

def applyChange (change : Change J O) (v : Route.Request J O) :=
  change (activeSet v.1) (activeSet v.2.1) v.2.2

def second (change : Change J O) (x : Case J O K a n k s) :=
  switch (enabled x,applyChange change (positions e x,values e x,x.2.1),x.2.1)

def changeCost (a j o b : ℕ) :=
  1+(o+o)+(34000*(a+1)+7*a+90+((j+(j+o)+(6*j+(6*j+6*o))+b)+6*o))+o*(9*221+7)

def changed (j : Index J) (o : Index O) {change : Change J O}
    (hc : Code (applyChange change) b) :
    Code (second (a:=a) (s:=s) e change) (changeCost a j.count o.count b) := by
  let x := Code.read (f:=fun x : Case J O K a n k s => x.2.1)
    (r:=fun p => .inr (.inr (.inl p))) (fun _ _ => rfl) (Code.flags o)
  let c := columnCode (a:=a) (s:=s) (O:=O) e j Sum.inl
  let d := columnCode (a:=a) (s:=s) (O:=O) e j (fun i => Sum.inr (.inl i))
  let t := (c.both (d.both x)).thenDo (Route.requestOrder j o) hc
  exact (enableCode.both (t.both x)).thenDo (switchOrder o) (switchCode o)

noncomputable def data (change : Change J O) (x : Case J O K a n k s) :
    Payload J O K s := ((x.2.2.1,second e change x),third e x)

noncomputable def result (E : Matrix K J ℤ) (change : Change J O) (x : Case J O K a n k s) :=
  (switches e E x,data e change x)

def budget (a j o h s b d : ℕ) :=
  signBudget a j h s d + ((6*(j*s)+changeCost a j o b)+extraBudget a h s)

def write (j : Index J) (o : Index O) (q : Index K) {E : Matrix K J ℤ} {net : Net J K}
    (hp : net.Prints E d) {change : Change J O} (hc : Code (applyChange change) b) :
    Code (result (a:=a) (s:=s) e E change) (budget a j.count o.count q.count s b d) := by
  let x := Code.read (f:=fun x : Case J O K a n k s => x.2.2.1)
    (r:=fun p => .inr (.inr (.inr (.inl p)))) (fun _ _ => rfl) (j.bits s)
  let a₁ := switchBits (a:=a) (s:=s) (O:=O) e j q hp
  let a₂ := x.both (changed e j o hc)
  let a₃ := shifted (a:=a) (s:=s) (O:=O) e q
  exact ⟨a₁.plan.pair (a₂.plan.pair a₃.plan),a₁.correct.pair (a₂.correct.pair a₃.correct),
    a₁.cost.pair (a₂.cost.pair a₃.cost)⟩

end Payloads

end UnitaryQFT.Preprocessing.Wired
