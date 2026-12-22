import UnitaryQFT.Compact.Flags

/-! At each round we produce two lists of bits. The first records the edges used in this round and the second specifies the senders still waiting. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}


open Code

def jobs (a : Ports m n d) (x : Marks m) :=
  ((fun e : Fin m × Fin d => first a x e.1 e.2), rest a x)

def testPrice (d : ℕ) := 9*(d*34200+34200)+7

def roundCost (m n d b : ℕ) :=
  m+n+(6*m+m*loadCost d b)+(m*d*testPrice d+m*testPrice d)

def jobCode (a : Ports m n d) (b : ℕ) (h : Valid a b R) :
    Code (jobs a) (roundCost m n d b) := by
  let L := Index.fin m
  let H := Index.fin n
  let p := (read (reads_id (Marks m)) (flags L)).both (freeCode a b h)
  let t := vector (edgeOrder m d)
    (v:=fun e (x : Panel m n) => tests a x e.1 e.2) (fun e => testCode a e.1 e.2)
  let u := vector L (v:=fun i (x : Panel m n) => pending a x i) (pendingCode a)
  refine (p.thenDo (joinOrder (flags L) (flags H)) (t.both u)).same ?_
  intro x
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [pending,jobs,rest,retired]

abbrev PairBits (m d : ℕ) := Edges m d × Edges m d

def unite (m d : ℕ) :
    Code (fun z : PairBits m d => fun e => z.1 e || z.2 e) (m*d*(9*(6+6+99)+7)) :=
  vector (edgeOrder m d) (v:=fun e (z : PairBits m d) => z.1 e || z.2 e)
    (fun e => (wire (A:=PairBits m d) (Sum.inl (e,()))).disj
      (wire (A:=PairBits m d) (Sum.inr (e,()))))

end Compact

end UnitaryQFT.Preprocessing.Wired
