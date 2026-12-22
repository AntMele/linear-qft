import UnitaryQFT.Tiles.Panel
import UnitaryQFT.Tiles.Toll

/-! Multiply two independent leading averages, one conjugated, by the acceptance probability for the dyadic bin. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}

open Crossing Sampling BitPlans.Code Routing Inverse
variable [Reg A] [Fintype A] [DecidableEq A]

def singleToll (h : Shape p q b) (z : Wires A (Mark p q)) :
    Block (fun x => toll (z.get x)) (10000000*q) := by
  let a := (Block.test (payCode h (Wires.root (Mark p q × Word q)).fst
    (Wires.root (Mark p q × Word q)).snd)).average (wordOrder q)
  have he : ∀ x : Mark p q, avg (fun y => if pay x y then (1:ℂ) else 0) = toll x := pay_mean h
  exact (z.act (joinOrder boolOrder (pointCodec p q).pins) (a.same he)).bound (by have := h.room;omega)

noncomputable def masses (x : ListMark m p q) :=
  ∏ i, if (x i).1 then mass (x i).2 else 1

theorem mass_ok (x : ListMark m p q) :
    (∏ i, toll (x i)) * (target false x * conj (target false x)) = masses x := by
  simp only [target,masses,map_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hu : valid (x i).2 <;> cases hv : (x i).1 <;>
    simp [kernel,toll,stem,mass,hu,hv]

theorem target_norm (h : Shape p q b) (t : Bool) (x : ListMark m p q) : ‖target t x‖ ≤ 1 := by
  rw [target,norm_prod]
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [kernel]
  split
  · split
    · exact (rate_lt h.even (by have := h.pos;omega) _).le
    · unfold stem;split
      · exact Crossing.leading_le _ _ _ (norm_turn _)
      · simp
  · simp

theorem masses_norm (x : ListMark m p q) : ‖masses x‖ ≤ 1 := by
  rw [masses,norm_prod]
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  split
  · exact mass_bound _
  · simp

def headCost (u : Correction.Settings) (k : ℕ) := 10000000*k + 8*cost u k
variable {u : Correction.Settings}

def heads (f : Wide.Ready u p) (e : m*Dyadic.wordWidth p ≤ k*2^p) :
    Wide.Net (masses (m:=m) (p:=p) (q:=Dyadic.wordWidth p))
      (2*(k*Correction.tol (Wide.divisor u) p)) (headCost u k * 2^p) := by
  let h := shape f.width_ok.large
  let t := panel f e false
  let v := markPins m p (Dyadic.wordWidth p)
  let y := times t (star t) v (target_norm h false)
  let z := Wires.root (ListMark m p (Dyadic.wordWidth p))
  let a := Routing.product (m:=m) (fun i => singleToll h (z.idx i))
  refine Wide.Net.bound (Wide.Net.same (attach a y v) mass_ok) (by rw [two_mul]) ?_
  unfold headCost
  have he := Nat.mul_le_mul_left 10000000 e
  ring_nf at he ⊢
  omega

end Tiles

end UnitaryQFT.Preprocessing.Wired
