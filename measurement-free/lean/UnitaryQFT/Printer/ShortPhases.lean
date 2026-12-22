import UnitaryQFT.Printer.DrawCuts

/-! The truncation degree is fixed. Unroll the midpoint recursion once for every retained term. -/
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
open Strips
variable {D₀ : ℕ} {u : ∀ i, Strips.Ready (p i) (s i+t i) (h i) (b i) D₀}

namespace Blocks

theorem none (S : Frame) (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] :
    Blocks S (fun i => Block.none (A i)) := by
  unfold Block.none
  apply Blocks.same
  exact test (Codes.fixed (Fast.fixed S false) A)

theorem one (S : Frame) (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] :
    Blocks S (fun i => Block.one (A i)) := by
  unfold Block.one
  apply Blocks.same
  exact test (Codes.fixed (Fast.fixed S true) A)

theorem raised {q : ∀ i, Strips.Ready (p i) (k i) (h i) (b i) D₀}
    (v : ShortData S p k h b) (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (j : ℕ) :
    Blocks S (fun i => Drawing.raised (q i) (A i) j) := by
  induction j with
  | zero =>
    simp only [Drawing.raised]
    apply Blocks.bound
    apply Blocks.same
    exact one S A
  | succ j ih =>
    simp only [Drawing.raised]
    apply Blocks.bound
    apply Blocks.same
    exact ih.prod (twiceBlock (q:=q) v A)

theorem degree (v : ShortData S p (fun i => s i+t i) h b)
    (fs : FastNat S s) (ft : FastNat S t) (j : ℕ) :
    Blocks S (fun i => Drawing.degreeBlock (s i) (t i) j (u i)) := by
  unfold Drawing.degreeBlock
  apply Blocks.bound
  exact (raised (q:=u) v _ j).prod (binomial fs ft (.const S j))

theorem part (v : ShortData S p (fun i => s i+t i) h b)
    (fs : FastNat S s) (ft : FastNat S t) (w j : ℕ) :
    Blocks S (fun i => Drawing.partBlock (u i) w j) := by
  induction w generalizing j with
  | zero =>
    simp only [Drawing.partBlock]
    apply Blocks.bound
    apply Blocks.same
    exact none S _
  | succ w ih =>
    simp only [Drawing.partBlock]
    apply Blocks.bound
    apply Blocks.same
    exact midpoint (Packed.grid fs ft).order (fs.add ft) (degree (u:=u) v fs ft j) (ih (j+1))

theorem localPhase (v : ShortData S p (fun i => s i+t i) h b)
    (fs : FastNat S s) (ft : FastNat S t) :
    Blocks S (fun i => Drawing.localPhase (u i)) := by
  unfold Drawing.localPhase Drawing.basic
  apply Blocks.bound
  apply Blocks.same
  apply Blocks.amp _ (Packed.grid fs ft).order (fs.add ft)
  apply Blocks.same
  exact part (u:=u) v fs ft D₀ 0

end Blocks

end UnitaryQFT.Preprocessing.Wired.Printer
