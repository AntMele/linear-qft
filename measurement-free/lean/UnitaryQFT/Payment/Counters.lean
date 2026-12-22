import UnitaryQFT.Checks.Meters
import UnitaryQFT.Checks.Eighth
import UnitaryQFT.Checks.Mass
import UnitaryQFT.Circle.Average
import UnitaryQFT.Routing.Prefix

/-! A digit digitRequest costs its position plus one. The distance and digit counters fit together in the same word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Payment

open Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] widthAt Routing.width

abbrev Angles (p : ℕ) := Fin (Select.slots p) → Word (p+5)
abbrev DigitRequest (p : ℕ) := Multiplicity.WithDegree (Select.slots p) (p+5)

def digitRequest (x : Dims p) (a : Angles p) : DigitRequest p := (↑(degree x),a)
def total (z : Data c p) (a : Angles p) :=
  charges z + Circle.mass (digitRequest z.2.1 a)

theorem requested (h : Aligned.Ready c p) (x : Dims p) (a : Angles p) :
    (digitRequest x a).1.val = degree x := by
  simp only [digitRequest,ZMod.val_natCast,Nat.mod_eq_of_lt (k_fits h x)]

theorem digits_lt (h : Aligned.Ready c p) (r : DigitRequest p) :
    Circle.mass r < 2^Slot.width (p+5) :=
  Circle.mass_fits (h.counts.size.limit.trans (Nat.pow_le_pow_right (by decide) (by omega))) r

theorem sum_lt_meter (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hf : Distant.fits x = true) (X : Streams) (z : Labels c p) (a : Angles p) :
    total (data X x z) a < 2^widthAt p := by
  have ha := charges_lt h hx hf X z
  have hb := digits_lt h (digitRequest x a)
  have hc : Slot.width (p+5)+1 ≤ widthAt p := by unfold Slot.width widthAt Routing.width; omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  rw [pow_succ]
  change charges (data X x z) + Circle.mass (digitRequest x a) < _
  change charges (data X x z) < 2^Slot.width (p+5) at ha
  omega

theorem enough (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hp : 0 < degree x) (hf : Distant.fits x = true) {X : Streams} {z : Labels c p}
    (ht : Checks.test true (data X x z) ≠ 0) (a : Angles p) :
    4*credit x ≤ total (data X x z) a :=
  (credit_small (by have := h.large;omega) hp).trans
    ((lower h hx hf ht).trans (Nat.le_add_right _ _))

end Payment

end UnitaryQFT.Preprocessing.Wired
