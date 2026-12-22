import UnitaryQFT.Omitted.Acceptance
import UnitaryQFT.Omitted.Factors

/-! The input pass multiplies the window test by the acceptance probability and the factorial factors. Rejected terms have zero amplitude and the constant term has amplitude one. -/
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

variable {N : ℕ}

noncomputable def term (z : Space c N p) : ℂ :=
  Checks.test true (toData true z) * acceptance z * Quotients.expression c (proposal z.2.2.1).2

def termCost (c : Compact.Machine) := testCost c + controlCost c + factorCost c

def termCircuit (h : Ready c p) (hh : N = 2^p) :
    Wide.Net (term (c:=c) (N:=N) (p:=p)) (1/2^Quotients.limit p) (termCost c*2^p) := by
  let a := (windowBlock h.plan true hh).prod (acceptanceBlock h hh)
  refine Wide.Net.bound (Tiles.attach a (factors h N) (a:=spaceWidth c N p) (pins c N p))
    le_rfl ?_
  unfold termCost
  rw [add_mul,add_mul]

theorem input_eq (h : Ready c p) (z : Space c N p) :
    (if decide (z.2.1 = 0) then if Payment.allowed h.plan z.2.2.1 then term z else 0 else 1) =
      Payment.before h.plan (ViewBits.stream true z.1) z.2 := by
  simp only [decide_eq_true_eq,Payment.before]
  split
  · split
    next ht =>
      rw [term,acceptance_eq h.plan z ht]
      rfl
    next => rfl
  · rfl

def inputCost (c : Compact.Machine) :=
  76*(9*projectionCost c+810+termCost c) + 800000000

def input (h : Ready c p) (hh : N = 2^p) :
    Wide.Net (fun z : Space c N p => Payment.before h.plan (ViewBits.stream true z.1) z.2)
      (1/2^Quotients.limit p) (inputCost c*2^p) := by
  let a := Omitted.filter (termCircuit h hh) (m:=spaceWidth c N p)
    (pins c N p) (checkCode h.plan N)
  let b := Omitted.guard a (m:=spaceWidth c N p) (pins c N p) (switch c N p) (by positivity)
  refine Wide.Net.bound (Wide.Net.same b (input_eq h)) le_rfl ?_
  have := Nat.lt_two_pow_self (n:=p)
  unfold inputCost
  ring_nf
  omega

end Omitted

end UnitaryQFT.Preprocessing.Wired
