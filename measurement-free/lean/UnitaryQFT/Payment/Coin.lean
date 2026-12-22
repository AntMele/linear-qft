import UnitaryQFT.Payment.Counters

/-! The register test and its exact average. The three extra bits are independent of the digit indices and of the zero prefix. -/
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

def coin (x y : Meter p) (u : Checks.Random p) : Bool :=
  (u.1 != 0) && Routing.chargeOk (p:=p+4) (x,y,u.2)

theorem coin_iff (hk : k ≤ n) (hn : n < 2^widthAt p) (u : Checks.Random p) :
    coin (↑k) (↑n) u = true ↔ n ≤ Checks.bits p ∧ pay (n-k) u := by
  unfold widthAt at hn
  have ha := hk.trans_lt hn
  simp only [coin,chargeOk,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,pay,Checks.bits,
    ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hn,hk]
  tauto

noncomputable def cash (p k n : ℕ) (b : Bool) :=
  avg (fun u : Checks.Random p => if b && coin (↑k) (↑n) u then (1:ℂ) else 0)

theorem cash_eq (hk : k ≤ n) (hn : n < 2^widthAt p) (b : Bool) :
    cash p k n b = if b = true ∧ n ≤ Checks.bits p then (7:ℂ)/2^(n-k+3) else 0 := by
  unfold cash
  simp only [Bool.and_eq_true,coin_iff hk hn,← and_assoc]
  split
  next h =>
    simp only [h,true_and]
    simpa only [mul_one] using payment (p:=p) (by omega : n-k ≤ Checks.bits p) 1
  next h => simp only [h,false_and,ite_false,avg_constant]

def accepted (z : Data c p) (a : Angles p) (u : Checks.Random p) :=
  Circle.accepts c (digitRequest z.2.1 a) &&
    coin (↑(credit z.2.1)) (↑(total z a)) u

noncomputable def probability (z : Data c p) (a : Angles p) :=
  avg (fun u : Checks.Random p => if accepted z a u then (1:ℂ) else 0)

theorem probability_eq (z : Data c p) (a : Angles p)
    (hk : credit z.2.1 ≤ total z a) (hn : total z a < 2^widthAt p) :
    probability z a = if Circle.accepts c (digitRequest z.2.1 a) = true ∧ total z a ≤ Checks.bits p
      then (7:ℂ)/2^(total z a-refund z.2.1) else 0 := by
  have he : total z a - credit z.2.1 + 3 = total z a - refund z.2.1 := by
    unfold credit at hk ⊢
    omega
  have hc := cash_eq hk hn (Circle.accepts c (digitRequest z.2.1 a))
  rw [he] at hc
  exact hc

end Payment

end UnitaryQFT.Preprocessing.Wired
