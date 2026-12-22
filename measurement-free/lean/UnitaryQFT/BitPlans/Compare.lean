import UnitaryQFT.BitPlans.Gates

/-! Read out one threshold comparison, allowing thresholds outside the word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

def test (s t : ℕ) (b : Bool) :
    Code (fun x : Word s => Amplifier.initial b x.val t) (34000*(s+1)) := by
  by_cases ht : t < 2 ^ s
  · have hc := compare_has b false t.testBit ht (by intros; rfl)
    simp only [Amplifier.sign,Bool.false_xor] at hc
    let r : Pos (Bool × Word s) ≃ Pos (Word s × Bool) :=
      Equiv.sumComm (Pos Bool) (Pos (Word s))
    refine ⟨Plan.clean (view (mark (wordOrder s) (compare s b false t.testBit)) r),?_,
      (Plan.clean_cost ((mark_size (compare_size s b false t.testBit) (wordOrder s)).view r)).mono
        (by omega)⟩
    apply Plan.clean_has ((mark_has (f:=fun x => Amplifier.initial b x.val t) hc
      (wordOrder s)).viewMove (Equiv.prodComm _ _) r (by
        rintro ⟨x,y⟩ (i|i) <;> rfl))
    intro x
    change (x,Bool.xor false (Amplifier.initial b x.val t)) = _
    simp
  · refine ((fixed true (Word s)).same (v:=fun x => Amplifier.initial b x.val t) ?_).weaken
      (by omega)
    intro x
    have := ZMod.val_lt x
    have hy : x.val < t := by omega
    simp [Amplifier.initial,hy,hy.le]

def ltConst (s t : ℕ) : Code (fun x : Word s => decide (x.val < t)) (34000*(s+1)) :=
  test s t false

def leConst (s t : ℕ) : Code (fun x : Word s => decide (x.val ≤ t)) (34000*(s+1)) :=
  test s t true

def isZero (s : ℕ) : Code (fun x : Word s => decide (x = 0)) (34000*(s+1)) :=
  (leConst s 0).same (by intro x; simp [ZMod.val_eq_zero])

def eqConst (s t : ℕ) : Code (fun x : Word s => decide (x.val = t)) (68100*(s+1)) :=
  (((leConst s t).meet (ltConst s t).inv).same (v:=fun x => decide (x.val = t)) (by
    intro x; apply Bool.eq_iff_iff.mpr; simp; omega)).weaken (by omega)

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
