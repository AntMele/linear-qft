import UnitaryQFT.Payment.Weights

/-! After averaging over bit pairs, digits and multiplicities, each retained term has the coefficient of the grouped Taylor polynomial. -/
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


attribute [local irreducible] Routing.width

theorem power_balance (x : Dims p) :
    (2:ℂ)^refund x =
      2^tax x * 2^(BitPairs.labelCost p * degree x) *
        2^((p+5)*degree x) * 2^((p+5)*degree x) * 8^degree x := by
  rw [show (8:ℂ) = 2^3 by norm_num,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
  congr 1
  unfold refund BitPairs.labelCost
  ring

theorem digits_average (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p) :
    avg (fun a : Angles p => Circle.contribution (digitRequest x a)) =
      Grouped.scale p ^ degree x / 2^((p+5)*degree x) := by
  let v : Slot.Count (p+5) := ↑(degree x)
  have he : v.val = degree x := ZMod.val_natCast_of_lt (k_fits h x)
  have hq := Circle.expectation (m:=Select.slots p) (v:=v) (he.trans_le hx)
  rw [he] at hq
  exact hq

theorem scaled (h : Aligned.Ready c p) {x : Dims p} (hx : degree x ≤ Select.slots p)
    (hf : Distant.fits x = true) (X Y : Streams) :
    avg (ideal (c:=c) X Y (x,correct (Select.slots p) x)) / 2^tax x =
      7 * (Grouped.weight (Distant.base p X Y) x * Grouped.coefficient x) := by
  let y := correct (Select.slots p) x
  have he := Crossing.avg_times (Checks.draw (c:=c) X Y x)
    (fun a : Angles p => Circle.contribution (digitRequest x a))
  change avg (fun z : Extras c p => 7*2^refund x*Quotients.expression c y *
    (Checks.draw X Y x z.1 * Circle.contribution (digitRequest x z.2))) / _ = _
  rw [avg_mul,he,Checks.expected h hx hf,digits_average h hx,Checks.scaling,Grouped.coefficient,
    power_balance]
  unfold y
  rw [Quotients.reduce c h.counts.strict hx]
  field_simp

end Payment

end UnitaryQFT.Preprocessing.Wired
