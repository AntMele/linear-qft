import UnitaryQFT.Quotients.Thresholds

/-! A single reversible comparison, averaged over a uniform word, contributes the required fraction to the zero block. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Quotients

variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}
open Select


open Sampling Drawing

def check (x : Word (b+1) × Word b) := decide (x.2.val < x.1.val)

def checkCode (b : ℕ) :
    Code (check (b:=b)) (5000*(b+1)) := by
  let z := Wires.root (Word (b+1) × Word b)
  let t := z.snd.project (wordOrder b) (liftWidth b (b+1))
  let v := (t.both z.fst.word).thenDo (joinOrder (wordOrder _) (wordOrder _)) (before _)
  refine (v.same ?_).weaken (by omega)
  intro x
  have h := (ZMod.val_lt x.2).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_succ b))
  change decide ((x.2.val : Word (b+1)).val < x.1.val) = _
  rw [ZMod.val_natCast_of_lt h]
  rfl

theorem expectation (v : Word (b+1)) :
    avg (fun y : Word b => if check (v,y) then (1:ℂ) else 0) = portion v := by
  simp only [avg_words,check,decide_eq_true_eq]
  rw [Series.Parts.word_sum (fun i => if i < v.val then (1:ℂ) else 0),←sum_filter]
  have hf : {i ∈ range (2^b) | i < v.val} = range (min v.val (2^b)) := by
    ext x; simp [and_comm]
  rw [hf]
  simp [portion]

def fraction (b : ℕ) : Block (portion (b:=b)) (50000*(b+1)) :=
  (((Block.test (checkCode b)).average (wordOrder b)).same (expectation (b:=b))).bound
    (by omega)

end Quotients

end UnitaryQFT.Preprocessing.Wired
