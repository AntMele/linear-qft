import UnitaryQFT.Multiplicity.Average
import UnitaryQFT.Multiplicity.Factors

/-! The circuit returning the two count lists and the acceptance flag. Even failed choices respect the gate and space bounds. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}


def coinsPins (g K p : ℕ) := joinOrder (randomPins g p) (arr (wordOrder p) K)
def pairPins (g K p : ℕ) := joinOrder (arr (wordOrder p) g) (arr (wordOrder p) K)

def eligibleCode (h : g ≤ 2^p) (K : ℕ) :
    Code (eligible (g:=g) (p:=p) K) (5000000*(g+1)*(p+1)) := by
  let t := sumCode g p
  let a := (t.thenDo (wordOrder _) (leConst _ 0)).inv
  let b := t.thenDo (wordOrder _) (leConst _ K)
  refine ((a.meet b).same ?_).weaken ?_
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp [eligible,ZMod.val_natCast_of_lt (sum_lt h x),Nat.pos_iff_ne_zero]
  · unfold sumCost Slot.cost Slot.width;ring_nf;omega

def stage (z : Coins g K p) := (accept z.1,proposal z)

def stageCost (g K p : ℕ) := 9000000*(g+K+1)*(p+1)

def stageCode (h : g ≤ 2^p) (K : ℕ) :
    Code (stage (K:=K) (g:=g) (p:=p)) (stageCost g K p) := by
  let r := Wires.root (Coins g K p)
  let a := r.fst.project (randomPins g p) (sampleCode g p)
  let b := r.snd.read (arr (wordOrder p) K)
  let t := Wires.root ((Bool × ListOf g p) × ListOf K p)
  let y := (t.fst.snd.pair t.snd).project (pairPins g K p) (clipCode h K)
  let e := joinOrder (joinOrder boolOrder (arr (wordOrder p) g)) (arr (wordOrder p) K)
  exact ((a.both b).thenDo e (t.fst.fst.flag.both y)).weaken
    (by unfold clipCost stageCost;ring_nf;omega)

def constantCost (c : Compact.Machine) := 130000000+factor c

def generate (h : Ready c g K p d) : Code (fun z : Coins g K p => (passed h.groups z,proposal z))
    (constantCost c*2^p) := by
  let r := Wires.root (Bool × Pair g K p)
  let a := r.snd.fst.project (arr (wordOrder p) g) (eligibleCode h.limit K)
  let t := r.snd.project (pairPins g K p) (linear h)
  let y := ((r.fst.flag.meet a).meet t).both (r.snd.read (pairPins g K p))
  refine ((stageCode h.limit K).thenDo (joinOrder boolOrder (pairPins g K p)) y).weaken ?_
  have h1 := h.room
  have h2 := h.size.upper
  have h3 := h.size.limit
  have h4 := Nat.lt_two_pow_self (n:=p)
  unfold constantCost stageCost
  ring_nf at h1 h2 ⊢
  omega

theorem verified (h : Ready c g K p d) :
    (generate h).plan.Computes (fun z : Coins g K p => (passed h.groups z,proposal z)) ∧
    (generate h).plan.Cost (constantCost c*2^p) ∧
    ∀ f : Pair g K p → ℂ,
      Sampling.avg (fun z : Coins g K p => if passed h.groups z then f (proposal z) else 0) =
        ∑ x : ListOf g p, if eligible K x then f (x,correct K x) / 2^tax x else 0 :=
  ⟨(generate h).correct,(generate h).cost,exact_weight h⟩

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
