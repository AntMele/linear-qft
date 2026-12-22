import UnitaryQFT.Multiplicity.Draw
import UnitaryQFT.Lottery.Distribution

/-! Sample the nonzero groups by their successive distances. Only selected groups use a word to choose a positive count. -/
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


open Sampling Compact Lottery

def active (x : ListOf g p) : Marks g := fun i => decide (x i ≠ 0)
def fee (x : ListOf g p) := p*Gaps.pop (active x) + p*(Gaps.pop (active x)+1)
def amount (v : Bool) (x : Word p) : Word p := if v then x else 0
def allow (v : Bool) (x : Word p) := if v then decide (x ≠ 0) else true
def allot (v : Marks g) (x : ListOf g p) (i : Fin g) := amount (v i) (x i)
def permit (v : Marks g) (x : ListOf g p) :=
  @decide (∀ i, allow (v i) (x i) = true) Fintype.decidableForallFintype

theorem single (v : Bool) (x : Word p) :
    probability (amount v) (allow v) x =
      if v = decide (x ≠ 0) then 1 / 2^(if v then p else 0) else 0 := by
  cases v
  · by_cases h : x = 0 <;> simp [h,probability,amount,allow,avg_constant, eq_comm]
  · have hh (y : Word p) : (y ≠ 0 ∧ y = x) ↔ (x ≠ 0 ∧ y = x) := by
      by_cases h : y = x <;> simp [h]
    by_cases h : x = 0 <;> simp [probability,amount,allow,hh,h,avg_words]

theorem distribution (v : Marks g) (x : ListOf g p) :
    probability (allot v) (permit v) x =
      if v = active x then 1/2^(p*Gaps.pop v) else 0 := by
  unfold allot permit
  refine (independent (fun i z => amount (v i) z) (fun i => allow (v i)) x).trans ?_
  simp only [single,Fintype.prod_ite_zero,prod_div_distrib,prod_const_one,
    prod_pow_eq_pow_sum,funext_iff,active,Gaps.pop,mul_sum]
  simp

abbrev Random (g p : ℕ) := Gaps.Source g p × ListOf g p

def sample (z : Random g p) := allot (Gaps.run z.1).2 z.2
def accept (z : Random g p) := decide ((Gaps.run z.1).1 = 0) && permit (Gaps.run z.1).2 z.2

theorem count_avg (hg : g < 2^p) (f : ListOf g p → ℂ) :
    avg (fun z : Random g p => if accept z then f (sample z) else 0) =
      ∑ x, f x / 2^fee x := by
  let t (v : Marks g) := avg (fun z : ListOf g p => if permit v z then f (allot v z) else 0)
  rw [avg_pairs]
  calc
    _ = avg (fun x : Gaps.Source g p => Gaps.test t (Gaps.run x)) := by
      apply congrArg avg
      funext x
      by_cases h : (Gaps.run x).1 = 0 <;> simp [Gaps.test,t,sample,accept,h,avg_constant]
    _ = _ := by
      rw [Gaps.masks_avg hg]
      simp only [t,Lottery.expand,distribution,ite_mul,zero_mul,sum_div,ite_div,zero_div]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp [fee,pow_add,div_eq_mul_inv]
      ring

theorem pop_le (x : ListOf g p) : Gaps.pop (active x) ≤ degree x := by
  apply sum_le_sum
  intro i _
  simp only [active,decide_eq_true_eq,values]
  split
  · rename_i h
    exact Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp h)
  · omega

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
