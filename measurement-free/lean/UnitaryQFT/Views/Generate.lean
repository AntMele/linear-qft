import UnitaryQFT.Views.Direction

/-! Compute the shifted full words once per pass. The local windows then use direct addressing, with cost proportional to their combined width, even when two windows overlap. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace ViewBits

open Probes Panels BitPairs Aligned BitPlans BitPlans.Code Order Routing Drawing Compact
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf BitPairs.size Select.smallWidth Select.cutoff

variable {N : ℕ}


abbrev Source (N : ℕ) := Retain.WithShifts N
abbrev Bundle (p : ℕ) := Panels.Records (levelOf p) (2*size p) × Views (2^p)

def raw (pre : Bool) (x : Source N) : Views N :=
  if pre then (x.1+x.2.1,x.1,x.2.1) else (x.1-x.2.2,x.2.2,x.1-x.2.2)

def stream (pre : Bool) (x : Source N) : Streams := orient pre (raw pre x)

theorem input_eq (x : Word N) (a : Shift N) :
    stream true (x,a) = BitPairs.input a x := rfl
theorem output_eq (y : Word N) (a : Shift N) :
    stream false (y,a) = BitPairs.outputBits a y := rfl

def rawCode (pre : Bool) (N : ℕ) : Code (raw (N:=N) pre) (2000*(N+1)) := by
  let z := Wires.root (Source N)
  let x := z.fst.word
  let a := z.snd.fst.word
  let t := z.snd.snd.word
  cases pre
  · exact ((x.minus t).both (t.both (x.minus t))).weaken (by omega)
  · exact ((x.plus a).both (x.both a)).weaken (by omega)

def localCode (h : Aligned.Ready c p) (pre : Bool) (N : ℕ) :
    Code (fun z : Views N => extract p (orient pre z)) (366*2^p) := by
  let t := Code.gather (Index.fin (intervalsOf p)) (fieldCodec (2*size p)).pins
    (v:=fun i (z : Views N) => pack (2*size p) (offset (i.val*size p) (orient pre z)))
    (fun i => portionCode pre N (i.val*size p) (2*size p))
  refine t.weaken ?_
  have hi := intervals_ok h
  simp only [Index.fin]
  ring_nf at hi ⊢
  omega

def fullCode (pre : Bool) (p N : ℕ) :
    Code (fun z : Views N => pack (2^p) (orient pre z)) (18*2^p) := by
  refine (portionCode pre N 0 (2^p)).same fun z => ?_
  simp [offset]

def render (p : ℕ) (X : Streams) : Bundle p := (extract p X,pack (2^p) X)

def generate (h : Aligned.Ready c p) (pre : Bool) (hh : N = 2^p) :
    Code (fun x : Source N => render p (stream pre x)) (5000*2^p) := by
  let a := (localCode h pre N).both (fullCode pre p N)
  exact ((rawCode pre N).thenDo (fieldCodec N).pins a).weaken
    (by have he : 0 < 2^p := by positivity
        omega)

def pinsFor (p : ℕ) := joinOrder (arr (fieldCodec (2*size p)).pins (intervalsOf p))
  (fieldCodec (2^p)).pins
def pitch (p : ℕ) :=
  intervalsOf p*(2*size p+(2*size p+2*size p))+(2^p+(2^p+2^p))

theorem pitch_le (h : Aligned.Ready c p) : pitch p ≤ 9 * 2^p := by
  have he := intervals_ok h
  unfold pitch
  ring_nf at he ⊢
  omega

end ViewBits

end UnitaryQFT.Preprocessing.Wired
