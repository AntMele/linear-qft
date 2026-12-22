import UnitaryQFT.Routing.Debits
import UnitaryQFT.Unary.Check

/-! The prefix check subtracts the number of bits already used from the price. It reads the resulting number of low bits only if both inequalities hold. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


open Wires Sampling

abbrev Counters (p : ℕ) := Word (width p) × Word (width p) × Pad p
def counterPins (p : ℕ) :=
  joinOrder (wordOrder (width p)) (joinOrder (wordOrder (width p)) (wordOrder (3*2^p)))

def chargeOk (z : Counters p) :=
  decide (z.1.val ≤ z.2.1.val) && decide (z.2.1.val ≤ 3*2^p) &&
  decide (silent (z.2.1.val-z.1.val) z.2.2)

theorem charge_eq (u v : Word (width p)) (a : Pad p) :
    (!decide (v.val < u.val) && decide (v.val ≤ 3*2^p) &&
     decide (silent ((↑(v-u).val : Word (p+2))).val (a.val : Word (2^(p+2))))) =
    chargeOk (u,v,a) := by
  have he : (!decide (v.val < u.val)) = decide (u.val ≤ v.val) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [chargeOk,he]
  by_cases hv : u.val ≤ v.val
  · by_cases hf : v.val ≤ 3*2^p
    · have h : 3*2^p < 2^(p+2) := by
        rw [pow_add];have : 0 < 2^p := by positivity
        omega
      have hw : (v-u).val = v.val-u.val := ZMod.val_sub hv
      have hz : a.val < 2^(2^(p+2)) :=
        (ZMod.val_lt a).trans_le (Nat.pow_le_pow_right (by decide) h.le)
      simp only [silent,hw,ZMod.val_natCast,Nat.mod_eq_of_lt hz,
        Nat.mod_eq_of_lt (show v.val-u.val < 2^(p+2) by omega)]
    · simp [hf]
  · simp [hv]

def chargeCode (p : ℕ) : Code (chargeOk (p:=p)) (1500000*2^p) := by
  let r := root (Counters p)
  let a := r.fst.word
  let b := r.snd.fst.word
  let t := (Order.earlier b a).inv.meet (b.thenDo (wordOrder _) (leConst _ (3*2^p)))
  let v := (b.minus a).thenDo (wordOrder _) (liftWidth _ (p+2))
  let u := r.snd.snd.project (wordOrder _) (liftWidth _ (2^(p+2)))
  let s := (v.both u).thenDo (joinOrder (wordOrder _) (wordOrder _)) (Unary.zerosCode (p+2))
  refine ((t.meet s).same (fun z => charge_eq z.1 z.2.1 z.2.2)).weaken ?_
  have := Nat.lt_two_pow_self (n:=p)
  rw [pow_add]
  unfold width
  omega

end Routing

end UnitaryQFT.Preprocessing.Wired
