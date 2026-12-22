import UnitaryQFT.Printer.GatherPlan

/-! Consecutive address ranges contain the unpaired rows and the two copies of each pair. -/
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


omit [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] in
theorem Packed.arr (y : Packed S x) (m : S → ℕ) :
    Order S (fun i => Gather.arr (x i) (m i)) :=
  (Order.refl _ _).arr y.order y.width

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] in
theorem Packed.bus (Y : Packed S l) (y : Packed S x)
    (fm : FastNat S m) (n : S → ℕ) (fp : FastNat S p) :
    Order S (fun i => busPins (l i) (x i) (m i) (n i) (p i)) :=
  (Y.pinOrder fm fp).join (y.arr n) (Y.pitch fm fp)

theorem Map.place (fm : FastNat S m) (fn : FastNat S n) :
    Map S (fun i => Gather.place (m:=m i) (n:=n i)) :=
  ((Order.refl S _).sum (orderFinSum fn n)).go.thenMap
    (orderFinSum fm (fun i => n i+n i)).go

theorem Packed.marks {f : ∀ i, D i → Data (m i) (p i) (A i)}
    {t : ∀ i, Code (f i) (h i)} (Y : Packed S l) (fm : FastNat S m) (fp : FastNat S p)
    (z : Codes S t) :
    Codes S (fun i => marksCode (l i) (t i)) :=
  z.map ⟨fun _ _ h => (h.inl _).inr _⟩ (Y.pinOrder fm fp) (Y.pitch fm fp)
    (Indexing.fin fm).flags fm (fun _ _ _ => rfl)

namespace Reduction

theorem adjacent (y : Reduction S R x C) (fm : FastNat S m) (fn : FastNat S n) :
    Codes S (fun i => adjCode (R i) (x i) (C i) (m i) (n i)) := by
  let V := y.codec
  let W := V.width.add V.width
  unfold adjCode
  apply Codes.gather (Indexing.fin fn) V.order V.width
    (((FastNat.const S 7).mul W).add y.cost)
  intro T r l j hj
  apply Codes.pre (y.merge.pull l) _ ((V.order.join V.order V.width).pull l) (W.pull l)
  have A := (Map.place fm fn).on l ((hj.inl _).inr _)
  have D := (Map.place fm fn).on l ((hj.inr _).inr _)
  let Z := fun i => Pos (B (r i))
  have U := ((Map.const Z A).pair (Map.refl _ Z)).elim ((Map.const Z D).pair (Map.refl _ Z))
  exact ⟨fun v _ h => (U.on v h).inr _⟩

theorem joinRows (y : Reduction S R x C) (fm : FastNat S m) :
    Codes S (fun i => joinCode (R i) (x i) (C i) (m i)) := by
  let V := y.codec
  let W := V.width.add V.width
  unfold joinCode
  apply Codes.gather (Indexing.fin fm) V.order V.width
    (((FastNat.const S 7).mul W).add y.cost)
  intro T r l j hj
  apply Codes.pre (y.merge.pull l) _ ((V.order.join V.order V.width).pull l) (W.pull l)
  unfold bothReads
  apply Map.elim
  · exact ⟨fun w _ h => (((hj.pull w).pair h).inl _).inr _⟩
  exact ⟨fun w _ h => (((hj.pull w).pair h).inr _).inr _⟩

end Reduction

end UnitaryQFT.Preprocessing.Wired.Printer
