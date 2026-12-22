import UnitaryQFT.Omitted.Registers

/-! The registers for the shifted input and the shared choices use linear total space. The same layout suffices for both passes. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Omitted

open Payment Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

abbrev Space (c : Compact.Machine) (N p : ℕ) := ViewBits.Source N × Tags c p
abbrev Result (p : ℕ) := Bool × Pairing p
variable {N : ℕ}

def shiftPins (N : ℕ) := joinOrder (wordOrder N) (joinOrder (wordOrder N) (wordOrder N))
def pins (c : Compact.Machine) (N p : ℕ) := joinOrder (shiftPins N) (tagPins c p)
def spaceWidth (c : Compact.Machine) (N p : ℕ) := (N+(N+N)) + tagWidth c p
def resPins (p : ℕ) :=
  joinOrder boolOrder (Multiplicity.pairPins (Aligned.groupsOf p) (Select.slots p) p)
def resWidth (p : ℕ) := 1 + (Aligned.groupsOf p*p + Select.slots p*p)
def names (c : Compact.Machine) (N p : ℕ) := (Wires.root (Space c N p)).snd.snd.fst

theorem space_le (h : Aligned.Ready c p) (hh : N = 2^p) :
    spaceWidth c N p ≤ (20+Checks.factor c)*2^p := by
  have ht := tag_le h
  unfold spaceWidth
  rw [add_mul] at ht ⊢
  omega

theorem res_le (h : Aligned.Ready c p) : resWidth p ≤ 5*2^p := by
  have := count_le h
  have := Select.slots_space p
  have := Nat.lt_two_pow_self (n:=p)
  unfold resWidth
  omega

def makeCost (c : Compact.Machine) := 49 + Multiplicity.constantCost c

def result (h : Aligned.Ready c p) (z : Space c N p) : Result p :=
  (Multiplicity.passed h.counts.groups z.2.2.1,proposal z.2.2.1)

def makeCode (h : Aligned.Ready c p) (N : ℕ) :
    Code (result (N:=N) h) (makeCost c*2^p) := by
  refine ((names c N p).project (b:=choiceWidth p) (choicePins p)
    (Multiplicity.generate h.counts)).weaken ?_
  unfold makeCost
  rw [add_mul]
  have := choice_le h
  omega

end Omitted

end UnitaryQFT.Preprocessing.Wired
