import UnitaryQFT.Slot.Receipt
import UnitaryQFT.Slot.Quarter

/-! The evaluation first selects the indices and the coefficient rows. It then tests the requested digits, applies the prefix test and records the total phase. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


abbrev Source (K p : ℕ) := Query K p × Sampling.Test (Sampling.reserve p)
abbrev State (K p : ℕ) := (Bool × Bool) × Source K p

def choose (m : ℕ) (z : Sampling.Draw K p) : State K p :=
  let vv := z.2.2.2
  let x := (z.2.1, vv.1)
  ((decide (z.1 = 0),sorted m (z.2.1,z.2.2.1)),(x,↑(required x),vv.2.1),vv.2.2)

def counts (x : Query K p) : Unary.Three (7+p) :=
  (↑(x.1.1.val+1),↑x.2.1.val,↑(positions x.2))

def valid (x : Query K p) :=
  decide (x.2.1.val ≤ K) && decide (positions x.2 ≤ 2^p)

def probe (z : Source K p) :=
  decide (passed (Unary.length p (counts z.1)).val z.2)

def result (f : Reader K p) (z : Source K p) : Bool × Word 2 :=
  ((valid z.1 && hits f z.1) && probe z, ↑(phase z.1.2))

abbrev Flags := (Bool × Bool) × Bool × Word 2
def report (z : Flags) : Series.Flag :=
  if z.1.1 then Series.flag (z.1.2 && z.2.1) z.2.2.val else Series.flag true 0

def label (m : ℕ) (f : Reader K p) (z : Sampling.Draw K p) : Series.Flag :=
  let x := choose m z
  report (x.1, result f x.2)

theorem report_true (x y : Bool) (n : ℕ) :
    Series.flagAmp (report ((true,x),y,↑n)) =
      if x && y then Complex.I^n else 0 := by
  have he : Complex.I^n = Complex.I^(n%4) := by
    conv_lhs => arg 2; rw [←Nat.mod_add_div n 4]
    rw [pow_add,pow_mul,Complex.I_pow_four,one_pow,mul_one]
  rw [report,if_pos rfl,Series.flag_eq,ZMod.val_natCast,he]
  rfl

theorem report_false (x y : Bool) (n : Word 2) :
    Series.flagAmp (report ((false,x),y,n)) = 1 := by simp [report,Series.flag_eq]

theorem probe_iff (z : Query K p) (hb : Budget p K) (hn : z.2.1.val ≤ K)
    (hu : z.1.1.val+1 ≤ z.2.1.val) (hh : positions z.2 ≤ 2^p)
    (y : Sampling.Test (Sampling.reserve p)) :
    probe (z,y) = true ↔ passed (Sampling.needed p (z.1.1.val+1) z.2.1.val (positions z.2)) y := by
  simp only [probe,counts,decide_eq_true_eq]
  rw [Unary.length_ok hb.positive (Nat.succ_pos _) hu hb.upper hn hh]

end Slot

end UnitaryQFT.Preprocessing.Wired
