import UnitaryQFT.Small.Join
import UnitaryQFT.Small.Wires
import UnitaryQFT.Small.Many

/-! Turning the acceptance bit and the low two bits of the degree into the three controls for the Taylor circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Series Inner Voting.Sort
open scoped Real
variable {w h n t m s d a b K : ℕ}

local notation "D" => (14+2*t)
local notation "K₀" => (2^m)
set_option maxHeartbeats 1300000


open BitPlans
abbrev Four := (Bool × Bool) × (Bool × Bool)

def turnFlags (v : Four) : Flag :=
  ((v.1.1 && !v.1.2,v.1.1 && (v.2.1 ^^ v.2.2)),v.1.1 && !v.2.1)

def fourOrder : Pos Four ≃ Fin 4 := joinOrder Code.bitsTwo Code.bitsTwo

def turnCode : Code turnFlags 220 := by
  let r (i : Pos Four) := Code.wire (A:=Four) i
  let active := r (.inl (.inl ()))
  let pass := r (.inl (.inr ()))
  let lo := r (.inr (.inl ()))
  let hi := r (.inr (.inr ()))
  exact (((active.meet pass.inv).both (active.meet (lo.xor hi))).both
    (active.meet lo.inv)).weaken (by decide)

theorem turn_eq (active pass : Bool) (k : ℕ) :
    turnFlags ((active,pass),k.testBit 0,k.testBit 1) =
      if active then flag pass (k+1) else flag true 0 := by
  cases active
  · rfl
  · have hh : (k.testBit 0 ^^ k.testBit 1) = decide (2 ≤ (k+1)%4) := by
      rw [Nat.testBit_succ,Nat.testBit_zero,Nat.testBit_zero]
      by_cases hl : k%2 = 1 <;> by_cases hu : k/2%2 = 1 <;>
        simp [hl,hu] <;> omega
    have hu : (!k.testBit 0) = decide ((k+1)%2 = 1) := by
      rw [Nat.testBit_zero]
      apply Bool.eq_iff_iff.mpr
      simp;omega
    simp only [turnFlags,Bool.true_and,hh,hu,if_true,Series.flag]

def first (w t m : ℕ) : Code (fun v : Source w t m => v.2.1) 6 :=
  Code.read (r:=fun _ => Sum.inr (Sum.inr (Sum.inl ()))) (fun _ _ => rfl) boolOrder

def lowTwo (w t m : ℕ) (hm : 2 ≤ m) :
    Code (fun v : Source w t m => (bit v.2.2.1 0,bit v.2.2.1 1)) 12 :=
  Code.read (A:=Source w t m) (B:=Bool × Bool) (r:=Sum.elim (fun _ => .inr (.inr (.inr (.inl ⟨0,by omega⟩))))
    (fun _ => .inr (.inr (.inr (.inl ⟨1,by omega⟩))))) (by
      intro v j;cases j <;> rfl) Code.bitsTwo

def control (hm : 2 ≤ m) (p : Plan (Source w t m) Bool) : Program (Shift w) w t m :=
  (((first w t m).plan.pair p).pair (lowTwo w t m hm).plan).chain fourOrder turnCode.plan

theorem control_cost (hm : 2 ≤ m) {p : Plan (Source w t m) Bool} (hp : p.Cost a) :
    (control hm p).Cost (a+242) :=
  ((((first w t m).cost.pair hp).pair (lowTwo w t m hm).cost).chain turnCode.cost
    fourOrder).mono (by omega)

theorem control_has (hm : 2 ≤ m) (q : Split w h n t m) {p : Plan (Source w t m) Bool}
    (hp : p.Computes (fun v => decide (∀ j : Fin n,
      runSlice (inputs h j.val (piWord w) v) = true))) :
    (control hm p).Computes (label (tailParts w h t)) := by
  have hc := (((first w t m).correct.pair hp).pair (lowTwo w t m hm).correct).chain
    turnCode.correct fourOrder
  convert hc using 1
  funext v
  rw [Series.label,bit,bit,turn_eq]
  split
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,joint q]
  · rfl

end Small

end UnitaryQFT.Preprocessing.Wired
