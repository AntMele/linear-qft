import UnitaryQFT.Probes.Admissible

/-! A group reads from three equal-length windows. Each lookup uses just the low b address bits. The validity predicate separately rejects any address outside the window. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Probes

open BitPairs BitPlans BitPlans.Code Order Routing
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}

variable [Reg A] [Fintype A] [DecidableEq A]

abbrev Tags (m p : ℕ) := Fin m → Label p
abbrev Bits (m : ℕ) := Fin m → Bool

def address (pre : Bool) (x : Label p) := if pre then x.2.1 else x.1
def index (pre : Bool) (b : ℕ) (x : Label p) := (↑(address pre x).val : Word b)
def query (pre : Bool) (b : ℕ) (v : Word w) (z : Tags m p) : Bits m :=
  fun i => bit v (index pre b (z i)).val

def addr (pre : Bool) (z : Wires A (Label p)) : Wires A (Word p) :=
  if pre then z.snd.fst else z.fst

def indexCode (pre : Bool) (b : ℕ) (z : Wires A (Label p)) :
    Code (fun x => index pre b (z.get x)) (7*p+6*b) := by
  cases pre
  · exact (addr false z).project (wordOrder p) (liftWidth p b)
  · exact (addr true z).project (wordOrder p) (liftWidth p b)

def cost (c : Compact.Machine) (b w m p : ℕ) :=
  7*w + 100*m*(p+b+1) + Select.factor c*2^b

def queryCode (pre : Bool) (v : Wires A (Word w)) (z : Wires A (Tags m p))
    (h : Select.allowance c*(m+1)*(b+2)^5 ≤ 2^b) :
    Code (fun x => query pre b (v.get x) (z.get x)) (cost c b w m p) := by
  let ad := Code.gather (Index.fin _) (wordOrder b) (fun i => indexCode pre b (z.idx i))
  let e := joinOrder (wordOrder w) (arr (wordOrder b) m)
  exact ((v.word.both ad).thenDo e (Select.linear c w b m h)).weaken (by
    simp only [cost,Index.fin];ring_nf;omega)

def streams (v : Aligned.Views w) : Streams := (bit v.1,bit v.2.1,bit v.2.2)
def lookup (pre : Bool) (b : ℕ) (v : Aligned.Views w) (z : Tags m p) : Bits m :=
  fun i => BitPairs.select (streams v) (z i).2.2 (index pre b (z i)).val

def choose (h : Kind) (a b d : Bool) := if h.1 then d else if h.2 then b else a

theorem chosen (pre : Bool) (b : ℕ) (v : Aligned.Views w) (z : Tags m p) (i : Fin m) :
    choose (z i).2.2 (query pre b v.1 z i) (query pre b v.2.1 z i) (query pre b v.2.2 z i) =
      lookup pre b v z i := by
  simp only [lookup,BitPairs.select,choose,query,streams,ite_apply]

def chooseCode (z : Wires A Kind) (x y v : Wires A Bool) :
    Code (fun a => choose (z.get a) (x.get a) (y.get a) (v.get a)) 5000 :=
  (selectBy boolOrder z.fst.flag v.flag
    (selectBy boolOrder z.snd.flag y.flag x.flag)).weaken (by omega)

end Probes

end UnitaryQFT.Preprocessing.Wired
