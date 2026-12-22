import UnitaryQFT.Multiplicity.Linear
import UnitaryQFT.Multiplicity.Sample

/-! The two lists have exactly the desired joint weight. Unused random words are integrated out before summing over the active counts. -/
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


open Sampling

def eligible (K : ℕ) (x : ListOf g p) := decide (0 < degree x ∧ degree x ≤ K)
def tax (x : ListOf g p) := fee x + p * degree x

theorem tax_le {x : ListOf g p} (h : 0 < degree x) : tax x ≤ 4*p*degree x := by
  have := Nat.mul_le_mul_left p (pop_le x)
  have := Nat.le_mul_of_pos_right p h
  unfold tax fee
  ring_nf at *
  omega

abbrev Coins (g K p : ℕ) := Random g p × ListOf K p

def proposal (z : Coins g K p) : Pair g K p := clipped (sample z.1,z.2)

def passed (hd : g = 2^d) (z : Coins g K p) :=
  accept z.1 && eligible K (sample z.1) && valid hd (width K) (proposal z)

theorem Ready.strict (h : Ready c g K p d) : g < 2^p := by
  have ht : 1 ≤ Select.allowance c := by unfold Select.allowance;omega
  have hn : 1 ≤ (p+2)^6 := one_le_pow₀ (by omega)
  simpa only [one_mul,mul_one] using (Nat.mul_le_mul (Nat.mul_le_mul_right (g+1) ht) hn).trans h.few

theorem exact_weight (h : Ready c g K p d) (f : Pair g K p → ℂ) :
    avg (fun z : Coins g K p => if passed h.groups z then f (proposal z) else 0) =
      ∑ x : ListOf g p, if eligible K x then f (x,correct K x) / 2^tax x else 0 := by
  let t (x : ListOf g p) := if eligible K x then f (x,correct K x)/2^(p*degree x) else 0
  rw [avg_pairs]
  calc
    _ = avg (fun a : Random g p => if accept a then t (sample a) else 0) := by
      apply congrArg avg
      funext a
      by_cases ha : accept a = true
      · by_cases hb : eligible K (sample a) = true
        · have hk := ((of_decide_eq_true hb) : 0 < degree (sample a) ∧ degree (sample a) ≤ K).2
          simpa only [passed,ha,hb,Bool.true_and,proposal,clipped,t,ite_true] using
            (draw_avg h.groups (covers K) h.strict hk (fun y => f (sample a,y)))
        · simp [t,ha,hb,passed,avg_constant]
      · simp [ha,passed,avg_constant]
    _ = _ := by
      rw [count_avg h.strict]
      refine sum_congr rfl fun x _ => ?_
      unfold t
      split
      · rw [div_div,tax,pow_add,mul_comm]
      · simp

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
