import UnitaryQFT.Lottery.Labels

/-! Average first over the row descriptors and then over the distances. An unselected row imposes no conditions on its descriptor. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Lottery

open Compact Sampling Strips Digits
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Source (m k w : ℕ) := Gaps.Source m w × Draws m k

def label (z : Source m k w) := decodeAll (Gaps.run z.1).2 z.2
def valid (z : Source m k w) := decide ((Gaps.run z.1).1 = 0) && accept (Gaps.run z.1).2 z.2

theorem label_avg (hm : m < 2^w) (f : Form m k → ℂ) :
    avg (fun z : Source m k w => if valid z then f (label z) else 0) =
      ∑ y, f y / 2^fee w y := by
  let g (v : Marks m) := avg (fun z : Draws m k =>
    if accept v z then f (decodeAll v z) else 0)
  rw [avg_pairs]
  calc
    _ = avg (fun x : Gaps.Source m w => Gaps.test g (Gaps.run x)) := by
      apply congrArg avg
      funext x
      by_cases h : (Gaps.run x).1 = 0 <;> simp [Gaps.test,g,label,valid,h,avg_constant]
    _ = _ := by
      rw [Gaps.masks_avg hm]
      simp only [g,expand,all,ite_mul,zero_mul,sum_div,ite_div,zero_div]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simp [fee,pow_add,div_eq_mul_inv]
      ring

abbrev Choice (p : ℕ) := Bool × Digit p

def select (z : Choice p) : Pick p := if z.1 then some z.2 else none

theorem choice_card (p : ℕ) : Fintype.card (Digit p) = 2^(p+2) := by
  simp [Digit,Tags,Word,ZMod.card,pow_add]
  ring

theorem select_prob (u : Pick p) : probability select (fun _ => true) u = 1/2^(coins p u) := by
  rw [probability,avg_pairs]
  have hb (g : Bool → ℂ) : avg g = (g true + g false) / 2 := by simp [avg]
  rw [hb]
  cases u with
  | none => simp [select,Strips.coins,avg_constant]
  | some x =>
    have hd : avg (fun z : Digit p => if z = x then 1 else 0) = 1/(2:ℂ)^(p+2) := by
      rw [avg,Fintype.sum_ite_eq',choice_card]
      simp
    simp [select,Strips.coins,avg_constant,hd]
    ring

variable [Fintype I] [DecidableEq I]

theorem select_avg (f : (I → Pick p) → ℂ) :
    avg (fun z : I → Choice p => f (fun i => select (z i))) =
      ∑ u, f u / 2^(∑ i, coins p (u i)) := by
  let ok (_ : I) (_ : Choice p) := true
  let pick (_ : I) := select (p:=p)
  let valid (z : I → Choice p) := decide (∀ i, ok i (z i) = true)
  have he (z : I → Choice p) : valid z = true := by simp [valid,ok]
  have hx := expand (fun z : I → Choice p => fun i => pick i (z i)) valid f
  simp only [he,if_true] at hx
  refine hx.trans (sum_congr rfl fun u _ => ?_)
  dsimp only [valid]
  rw [independent pick ok u]
  simp [pick,ok,select_prob,prod_pow_eq_pow_sum,div_eq_mul_inv,mul_comm]

end Lottery

end UnitaryQFT.Preprocessing.Wired
