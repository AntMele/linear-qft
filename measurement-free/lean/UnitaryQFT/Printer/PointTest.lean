import UnitaryQFT.Printer.Points
import UnitaryQFT.Printer.Blocks

/-! Generate the order tests and average over the auxiliary grid points. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ}
open BitPlans Replicate
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {p w J L : S → ℕ} {l : ∀ i, Codec (A i) (a i)} {x : ∀ i, Codec (B i) (b i)}
    {c : Compact.Machine}

open Drawing
variable {s t j w₁ : S → ℕ}

namespace Codes

theorem within (fs : FastNat S s) (ft : FastNat S t) (fj : FastNat S j) :
    Codes S (fun i => Drawing.within (s i) (t i) (j i)) := by
  let V := Indexing.fin fj
  have B := (fs.add ft).succ
  have P := (FastNat.const S 1300).mul B
  unfold Drawing.within
  apply Codes.weaken
  apply Codes.same
  apply Codes.meet
  · apply Codes.every V ((FastNat.const S 3100).mul B)
    intro T r l u hu
    exact insideGrid (fs.pull l) (ft.pull l) hu
  apply Codes.every V ((fj.mul (((FastNat.const S 9).mul P).add (.const S 34288))).add (.const S 34100))
  · intro T r l u hu
    apply Codes.every (Indexing.fin (fj.pull l)) (P.pull l)
    intro U e f v hv
    exact compareGrid (fs.pull (l.comp f)) (ft.pull (l.comp f)) (hu.pull f) hv

end Codes

theorem Blocks.binomial (fs : FastNat S s) (ft : FastNat S t) (fj : FastNat S j) :
    Blocks S (fun i => Drawing.binomial (s i) (t i) (j i)) := by
  let V := Packed.grid fs ft
  unfold Drawing.binomial
  apply Blocks.bound
  apply Blocks.same
  exact (Blocks.test (Codes.within fs ft fj)).average (V.arr j) (fj.mul V.width)

end UnitaryQFT.Preprocessing.Wired.Printer
