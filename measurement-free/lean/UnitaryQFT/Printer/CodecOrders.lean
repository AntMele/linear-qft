import UnitaryQFT.Printer.Compaction
import UnitaryQFT.Replicate.Generate

/-! The bit ordering for a pair of fields places the right field in the low bits. -/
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


structure Packed (S : Frame) {A : S → Type} [∀ i, Reg (A i)]
    [∀ i, Key (Pos (A i))] {a : S → ℕ} (l : ∀ i, Codec (A i) (a i)) : Prop where
  width : FastNat S a
  order : Order S (fun i => (l i).pins)

namespace Packed

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem pull (y : Packed S l) (v : Along T S r) :
    Packed T (fun i => l (r i)) := ⟨y.width.pull v,y.order.pull v⟩

theorem plain (fp : FastNat S p) : Packed S (fun i => Codec.plain (p i)) :=
  ⟨fp,orderWord _⟩

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] in
theorem prod (y : Packed S l) (z : Packed S x) :
    Packed S (fun i => (l i).prod (x i)) := by
  have E : Order S (fun i => Equiv.sumComm (Fin (a i)) (Fin (b i))) :=
    ⟨Map.flipSum S _ _,Map.flipSum S _ _⟩
  exact ⟨y.width.add z.width,(y.order.sum z.order).trans
    (E.trans ((orderFinSum z.width a).trans (orderCongr (fun i => Nat.add_comm (b i) (a i)))))⟩

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem layout (y : Packed S l) (fm : FastNat S m) :
    Order S (fun i => Replicate.layout (m i) (l i).pins) :=
  (Indexing.fin fm).flags.join ((Order.refl _ _).arr y.order y.width) fm

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem pinOrder (y : Packed S l) (fm : FastNat S m) (fp : FastNat S p) :
    Order S (fun i => Replicate.pinOrder (l i) (m i) (p i)) :=
  (Indexing.fin fm).flags.join ((Order.refl _ _).arr ((orderWord p).join y.order fp)
    (fp.add y.width)) fm

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem pitch (y : Packed S l) (fm : FastNat S m) (fp : FastNat S p) :
    FastNat S (fun i => Replicate.pitch (m i) (p i) (a i)) :=
  fm.add (fm.mul (fp.add y.width))

end Packed

end UnitaryQFT.Preprocessing.Wired.Printer
