import LinearQFT.Control.Product
import LinearQFT.Control.Queries

/-!
The language of the adaptive program.

The set of possible traces and the worst-case number of word operations
are denotational semantics. Executing a scan follows just the reply read
from the machine. The supremum over all replies occurs only in the cost
analysis. Decoding calls the verified RAM program on the two latest rows.
-/

noncomputable section
namespace LinearQFT.Control
open Assembly Factory Resource DecodeRAM

def chain : (n : ℕ) → (Fin n → Traces) → Traces
  | 0,_ => fixed []
  | n+1,L => follow (L 0) (chain n (fun i => L i.succ))

def respond (r : Sensor) (L : r.Reply → Traces) : Traces :=
  {t | ∃ z, ∃ u ∈ L z, r.tape z ++ u = t}

def State.product (s : State) (a b : Term) :=
  s.bind (shiftAdd (a.eval s) (b.eval s) (bits (a.eval s)))

def State.decoded (s : State) (p h d D : ℕ) : State :=
  let o : Checks p h := (unpack p h (s.rows 1),unpack p h (s.rows 0))
  s.push (packRow (compactCompute s.table d D o))

def decoderSteps (p h d D : ℕ) : ℕ :=
  decoder.ops (shape (4*h) h p d D) + 64*(h*(p+1)+1)

inductive Script
  | basic (k : Kernel)
  | seq (a b : Script)
  | test (v : Term) (yes no : Script)
  | loop (n : Term) (body : Script)
  | product (a b : Term) (body : Script)
  | sense (q : Query) (body : Script)
  | decode (p h : Term) (d D : ℕ) (body : Script)
deriving Repr

namespace Script

def paths (s : State) : Script → Traces
  | .basic k => fixed (k.eval s)
  | .seq a b => follow (a.paths s) (b.paths s)
  | .test v a b => if v.eval s = 0 then b.paths s else a.paths s
  | .loop n b => chain (n.eval s) (fun j => b.paths (s.bind j.val))
  | .product a b k => k.paths (s.product a b)
  | .sense q k => respond (q.eval s) (fun z => k.paths (s.push ((q.eval s).save z)))
  | .decode p h d D k => k.paths (s.decoded (min (p.eval s) s.width) (min (h.eval s) s.width) d D)

def steps (s : State) : Script → ℕ
  | .basic k => k.steps s
  | .seq a b => a.steps s + b.steps s + 1
  | .test v a b => (if v.eval s = 0 then b.steps s else a.steps s) + v.weight + 1
  | .loop n b => (∑ j : Fin (n.eval s), (b.steps (s.bind j.val) + 2)) + n.weight + 1
  | .product a b k => k.steps (s.product a b) + (a.weight + b.weight + 8*(bits (a.eval s)+1))
  | .sense q k =>
      let r := q.eval s
      Finset.univ.sup (fun z : r.Reply => k.steps (s.push (r.save z))) +
        64*(q.weight+1)*(r.work+1)
  | .decode p h d D k =>
      let a := min (p.eval s) s.width
      k.steps (s.decoded a (min (h.eval s) s.width) d D) + decoderSteps a (min (h.eval s) s.width) d D + p.weight+h.weight+1

end Script

end LinearQFT.Control
