import UnitaryQFT.Distant.Slots

/-! One joint lookup per stream suffices for all distant pairs. We also print a circuit for their total distance with the same linear gate bound. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Distant

open Probes BitPairs Aligned Multiplicity Grouped
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}


open BitPlans BitPlans.Code Order Routing Drawing
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff

abbrev Source (p : ℕ) := Word p × Tickets p
abbrev Input (p : ℕ) := Views (2^p) × Source p
def ticketOrder (p : ℕ) := arr (labelPins p) (globalSlots p)
def inputOrder (p : ℕ) := joinOrder (fieldCodec (2^p)).pins (joinOrder (wordOrder p) (ticketOrder p))
def afterOrder (p : ℕ) := joinOrder (fieldCodec (2^p)).pins (ctrlPins (globalSlots p) p)
def ticketWidth (p : ℕ) := globalSlots p*(p+(p+(1+1)))
def pitch (p : ℕ) := 2^p+(2^p+2^p)+(p+ticketWidth p)
def after (p : ℕ) := 2^p+(2^p+2^p)+(globalSlots p+ticketWidth p)

theorem few (h : Aligned.Ready c p) : globalSlots p ≤ 64*2^p :=
  (Nat.le_mul_of_pos_right _ (by have := h.large;omega : 0 < p)).trans (Window.global_ledger h)

theorem ticket_le (h : Aligned.Ready c p) : ticketWidth p ≤ 256*2^p := by
  have hh := few h
  have he := Window.global_ledger h
  unfold ticketWidth
  ring_nf at he ⊢
  omega

theorem pitch_le (h : Aligned.Ready c p) : pitch p ≤ 260*2^p := by
  have hl := ticket_le h
  have hh := Nat.lt_two_pow_self (n:=p)
  unfold pitch
  omega

def schedule (z : Input p) := (z.1,useFirst z.2.1.val z.2.2)
def control (z : Input p) := (schedule z).2
def amount (z : Input p) := debit (control z)
noncomputable def run (pre : Bool) (z : Input p) :=
  (Window.globalPart p).test pre (streams z.1) (control z)

def scheduleCode (h : Aligned.Ready c p) :
    Code (schedule (p:=p)) (60000000*2^p) := by
  let r := Wires.root (Input p)
  let a := r.fst.read (fieldCodec (2^p)).pins
  let b := r.snd.project (joinOrder (wordOrder p) (ticketOrder p)) (flagsCode _ _)
  refine (a.both b).weaken ?_
  have he := Window.global_ledger h
  have hi := few h
  have hp := Nat.lt_two_pow_self (n:=p)
  ring_nf at he ⊢
  omega

def expense (c : Compact.Machine) := 550000000 + Window.factorCost c*65

def generate (h : Aligned.Ready c p) (pre : Bool) :
    Block (run (p:=p) pre) (expense c*2^p) := by
  let y := Wires.root (Views (2^p) × Control (globalSlots p) p)
  let a := Window.farBlock h pre y.fst y.snd
  refine (a.pull (afterOrder p) (scheduleCode h)).bound ?_
  have hi := few h
  have ht := ticket_le h
  change 9*(60000000*2^p) + Window.factorCost c * 65 * 2^p + after p ≤ _
  unfold after expense
  rw [add_mul]
  omega

def distanceCode (h : Aligned.Ready c p) :
    Code (fun z : Input p => (↑(amount z):Word (counter p))) (220000000*2^p) := by
  let y := Wires.root (Views (2^p) × Control (globalSlots p) p)
  let a := y.snd.project (ctrlPins _ _) (debitCode _ _)
  refine ((scheduleCode h).thenDo (afterOrder p) a).weaken ?_
  have he := Window.global_ledger h
  have hi := few h
  have hp := Nat.lt_two_pow_self (n:=p)
  ring_nf at he ⊢
  omega

end Distant

end UnitaryQFT.Preprocessing.Wired
