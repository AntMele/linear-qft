import UnitaryQFT.Checks.Credit

/-! The credit circuit charges every positive count once and the total degree once. The repeated integer addition takes quadratic time in p, which is linear in the word length 2^p. -/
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


attribute [local irreducible] widthAt Routing.width

theorem credit_cast (x : Dims p) :
    (↑(2*p*Gaps.pop (active x)) + ↑((5*p+15)*degree x) + (↑(p+3:ℕ) : Meter p)) =
      (↑(credit x):Meter p) := by
  simp only [breakdown,Nat.cast_add]

def creditCore (hg : g ≤ 2^p) (hh : g*p ≤ 2*2^p) (hp : 4 ≤ p) (w : ℕ) (hw : w = widthAt p) :
    Code (fun z : ListOf g p => (↑(2*p*Gaps.pop (active z)) + ↑((5*p+15)*degree z)
      + (↑(p+3:ℕ) : Word w))) (4000000*2^p) := by
  let a := scaledCount g p w
  let b := scaledDegree hg w
  refine ((a.plus b).plus (number (p+3) w _)).weaken ?_
  have ht := square hp
  have hn := Nat.lt_two_pow_self (n:=p)
  subst w
  unfold timesCost sumCost Slot.cost Slot.width widthAt Routing.width
  ring_nf at hh ht ⊢
  omega

def creditCode (h : Aligned.Ready c p) :
    Code (fun z : Dims p => (↑(credit z):Meter p)) (4000000*2^p) :=
  (creditCore h.counts.limit (count_le h) (le_trans (by decide) h.large) _ rfl).same credit_cast

def kCode (h : Aligned.Ready c p) :
    Code (fun x : Dims p => (↑(degree x):Slot.Count (p+5))) (350000*2^p) := by
  let a := sumCode (Aligned.groupsOf p) p
  let b := a.thenDo (wordOrder _) (liftWidth _ (Slot.width (p+5)))
  refine (b.same ?_).weaken ?_
  · intro x
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (sum_lt h.counts.limit x)]
  · have hh := count_le h
    have hg := h.counts.limit
    have hp := Nat.lt_two_pow_self (n:=p)
    unfold sumCost Slot.cost Slot.width
    ring_nf at hh ⊢
    omega

theorem k_fits (h : Aligned.Ready c p) (x : Dims p) : degree x < 2^Slot.width (p+5) :=
  (sum_lt h.counts.limit x).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold Slot.width;omega))

theorem charges_meter (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hf : Distant.fits x = true) (X : Streams) (z : Labels c p) :
    charges (data X x z) < 2^widthAt p :=
  (charges_lt h hx hf X z).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold widthAt Routing.width Probes.counter Slot.width;omega))

end Checks

end UnitaryQFT.Preprocessing.Wired
