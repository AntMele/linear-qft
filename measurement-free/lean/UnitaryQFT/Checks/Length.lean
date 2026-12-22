import UnitaryQFT.Checks.Mass

/-! We reuse the same label registers at input and output. Their width and the widths of both lookup circuits are bounded without enumerating the possible labels. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Checks

open BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


def labelWidth (c : Compact.Machine) (p : ℕ) :=
  Panels.tokenWidth c p + Distant.ticketWidth p
def dataWidth (c : Compact.Machine) (p : ℕ) :=
  ViewBits.pitch p + (Aligned.groupsOf p*p + labelWidth c p)
def lowWidth (c : Compact.Machine) (p : ℕ) :=
  Panels.sourceWidth p + Panels.tokenWidth c p
def factor (c : Compact.Machine) := 300 + 24*c.ratio

theorem count_le (h : Aligned.Ready c p) : Aligned.groupsOf p * p ≤ 2*2^p := by
  have hc := (Nat.mul_le_mul_left (BitPairs.intervalsOf p) (Panels.wide h)).trans_eq
    (Panels.intervals_ok h)
  rw [Aligned.groupsOf,add_mul]
  exact (add_le_add hc hc).trans_eq (two_mul _).symm

theorem label_le (h : Aligned.Ready c p) : labelWidth c p ≤ factor c*2^p := by
  unfold labelWidth factor
  rw [add_mul,mul_comm 24]
  exact (add_le_add (Panels.token_le h) (Distant.ticket_le h)).trans (by omega)

theorem low_le (h : Aligned.Ready c p) : lowWidth c p ≤ factor c*2^p := by
  unfold lowWidth factor
  rw [add_mul,mul_comm 24]
  exact (add_le_add (Panels.source_le h) (Panels.token_le h)).trans (by omega)

theorem data_le (h : Aligned.Ready c p) : dataWidth c p ≤ (11+factor c)*2^p := by
  unfold dataWidth
  rw [add_mul]
  exact (add_le_add (ViewBits.pitch_le h) (add_le_add (count_le h) (label_le h))).trans (by omega)

def localWires (c : Compact.Machine) (p : ℕ) : Wires (Data c p) (Panels.Input c p) :=
  let z := Wires.root (Data c p)
  let a := Wires.array (fun i => z.snd.fst.idx (BitPairs.numbering p (.inl i)))
  (a.pair z.fst.fst).pair z.snd.snd.fst

def globalWires (c : Compact.Machine) (p : ℕ) : Wires (Data c p) (Distant.Input p) :=
  let z := Wires.root (Data c p)
  z.fst.snd.pair ((z.snd.fst.idx (Distant.special p)).pair z.snd.snd.snd)

def expense (c : Compact.Machine) := 55*factor c + Panels.expense c + (55*260+Distant.expense c)

def testBlock (h : Aligned.Ready c p) (pre : Bool) :
    Block (test (c:=c) (p:=p) pre) (expense c*2^p) := by
  let a := (localWires c p).act (Panels.inputOrder c p) (Panels.generate h pre)
  let b := (globalWires c p).act (Distant.inputOrder p) (Distant.generate h pre)
  refine (a.prod b).bound ?_
  change 55*lowWidth c p + Panels.expense c*2^p + (55*Distant.pitch p+Distant.expense c*2^p) ≤ _
  have hx := low_le h
  have hy := Distant.pitch_le h
  unfold expense
  ring_nf at hx hy ⊢
  omega

end Checks

end UnitaryQFT.Preprocessing.Wired
