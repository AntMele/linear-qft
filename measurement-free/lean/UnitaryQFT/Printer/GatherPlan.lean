import UnitaryQFT.Printer.DuplicateProgram
import UnitaryQFT.Gather.Generate
import UnitaryQFT.Printer.MergeRecords

/-! A return pass keeps the value in an active row and reads the identity element in every other row. -/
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

open Gather
variable {R : ∀ i, Reducer (B i)}
    {C : ∀ i, Code (fun z : B i × B i => (R i).join z.1 z.2) (g i)}


structure Reduction (S : Frame) {B : S → Type} [∀ i, Reg (B i)]
    [∀ i, Key (Pos (B i))] [∀ i, DecidableEq (B i)] {b g : S → ℕ}
    (R : ∀ i, Reducer (B i)) (x : ∀ i, Codec (B i) (b i))
    (C : ∀ i, Code (fun z : B i × B i => (R i).join z.1 z.2) (g i)) : Prop where
  codec : Packed S x
  cost : FastNat S g
  merge : Codes S C
  unit : Map S (fun i => atBit (R i).nil)

namespace Reduction

omit [∀ i, Fintype (B i)] in
theorem pull (y : Reduction S R x C) (h : Along T S r) :
    Reduction T (fun i => R (r i)) (fun i => x (r i)) (fun i => C (r i)) :=
  ⟨y.codec.pull h,y.cost.pull h,y.merge.pull h,y.unit.pull h⟩

theorem keep (y : Reduction S R x C) :
    Codes S (fun i => Gather.keep (x i) (R i).nil) := by
  unfold Gather.keep
  apply Codes.weaken
  apply Codes.assemble y.codec.order y.codec.width (.const S 221)
  intro T r l j hj
  apply Codes.same
  apply Codes.choose
  · apply Codes.wire; exact (Fast.trivial T).inl _
  · apply Codes.wire; exact hj.inr _
  apply Codes.fixed
  simp only [Codec.bits]
  exact y.unit.on l hj

theorem trim (y : Reduction S R x C) (fm : FastNat S m) :
    Codes S (fun i => trimCode (R i) (x i) (m i)) := by
  let V := y.codec
  unfold trimCode
  apply Codes.weaken
  apply Codes.gather (Indexing.fin fm) V.order V.width
    (((FastNat.const S 7).mul ((FastNat.const S 1).add V.width)).add
      ((FastNat.const S 3000).mul V.width))
  intro T r l j hj
  apply Codes.pre ((y.pull l).keep) _
    ((orderBool T).join (V.order.pull l) (.const T 1)) ((FastNat.const T 1).add (V.width.pull l))
  have A := (Map.const (fun _ : T => Unit) hj).pair (Map.refl _ _)
  have D := (Map.const (fun i => Pos (B (r i))) hj).pair (Map.refl _ _)
  exact ⟨fun h _ j => ((A.sum D).on h j).inr _⟩

end Reduction

end UnitaryQFT.Preprocessing.Wired.Printer
