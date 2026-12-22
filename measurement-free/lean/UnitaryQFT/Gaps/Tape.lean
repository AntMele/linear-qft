import UnitaryQFT.Gaps.Sequential
import UnitaryQFT.Gaps.Weights

/-! Store each successive counter in a fresh word. The counter just before a row determines whether that row is selected. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gaps

open BitPlans BitPlans.Code Compact Sampling
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Tape (m w : ℕ) := Fin (m+1) → Word w
abbrev Input (m w : ℕ) (i : Fin (m+1)) := Source m w × Outside (m+1) i (Word w)

def tape : {m : ℕ} → Source m w → Tape m w
  | 0, x => fun _ => x.1
  | m+1, x => Fin.cons x.1 (tape (m:=m) (next x.1 (x.2 0), Fin.tail x.2))

@[simp] theorem tape_start (x : Source m w) : tape x 0 = x.1 := by
  cases m <;> simp [tape]

@[simp] theorem tape_tail (x : Source (m+1) w) (i : Fin (m+1)) :
    tape x i.succ = tape (m:=m) (next x.1 (x.2 0),Fin.tail x.2) i := by
  rw [tape,Fin.cons_succ]

theorem tape_step (x : Source m w) (i : Fin m) :
    tape x i.succ = next (tape x i.castSucc) (x.2 i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rw [tape_tail,tape_start,Fin.castSucc_zero,tape_start]
    | succ i =>
      rw [tape_tail,Fin.castSucc_succ,tape_tail]
      exact ih _ i

def result (z : Tape m w) : Result m w :=
  (z (Fin.last m),fun i => decide (z i.castSucc = 0))

theorem from_tape (x : Source m w) : result (tape x) = run x := by
  induction m with
  | zero => exact Prod.ext rfl (Subsingleton.elim _ _)
  | succ m ih =>
    have h := ih (next x.1 (x.2 0),Fin.tail x.2)
    unfold run at h ⊢
    rw [out]
    dsimp only at h ⊢
    rw [← h]
    apply Prod.ext
    · exact tape_tail x (Fin.last m)
    · funext i
      cases i using Fin.cases with
      | zero => simp [result]
      | succ i => simp only [result, Fin.cons_succ, Fin.castSucc_succ, tape_tail]

def prev (i : Fin m) : {j // j ≠ i.succ} :=
  ⟨i.castSucc,(Fin.castSucc_lt_succ i).ne⟩

def compute (w : ℕ) (i : Fin (m+1)) : Input m w i → Word w :=
  Fin.cases (motive:=fun j => Input m w j → Word w)
    (fun z => z.1.1) (fun j z => next (z.2 (prev j)) (z.1.2 j)) i

theorem causal (m w : ℕ) : Causal (m:=m+1) (compute w) tape := by
  intro i x y hy
  cases i using Fin.cases with
  | zero => exact (tape_start x).symm
  | succ i =>
    change next (y (prev i)) (x.2 i) = _
    rw [hy (prev i) (Fin.castSucc_lt_succ i)]
    exact (tape_step _ _).symm

end Gaps

end UnitaryQFT.Preprocessing.Wired
