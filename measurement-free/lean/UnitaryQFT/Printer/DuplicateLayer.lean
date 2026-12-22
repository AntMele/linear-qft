import UnitaryQFT.Printer.DuplicateMerge
import UnitaryQFT.Printer.Layers

/-! At the next depth the printer reuses the list for the half-sized problem. -/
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


namespace Packed

theorem leaf (y : Packed S l) (q : HasGraph S c.net.reader) (fm : FastNat S m)
    (fp : FastNat S p) (hp : ∀ i, 0 < p i) :
    Codes S (fun i => produceCode (l i) c (p i) 0 (m i)) := by
  simp only [produceCode]
  exact (y.odd fm fp hp).thenDo (((Packed.plain fp).prod y).compress (c:=c) q fm (.const S 1))
    (y.pinOrder fm fp) (y.pitch fm fp)

theorem layer (y : Packed S l) (q : HasGraph S c.net.reader) (fm : FastNat S m)
    (fp : FastNat S p) (hp : ∀ i, 0 < p i) (fk : FastNat S k) (tk : Tiny S k)
    (prev : Codes S (fun i => produceCode (l i) c (p i) (k i) (c.size (2^k i)))) :
    Codes S (fun i => produceCode (l i) c (p i) (k i+1) (m i)) := by
  have B := fk.two tk
  have F := B.size c
  have A := fm.add (F.add F)
  have V := y.pitch fm fp
  have W := y.pitch F fp
  have R := (Packed.plain fp).prod y
  have D := (y.down fm fp).thenDo (R.compress (c:=c) q fm B) (y.pinOrder fm fp) V
  have L : Codes S (fun i => plainCode (l i) (m i) (p i)) := by
    unfold plainCode Codes Code.read
    exact Plans.fromRead (y.pinOrder fm fp) V ⟨fun _ _ h => h.inr _⟩
  rw [show (fun i => produceCode (l i) c (p i) (k i+1) (m i)) = _ from
    funext (fun i => produceCode.eq_2 (l i) c (p i) (m i) (k i))]
  apply Codes.weaken
  apply Codes.thenDo _ (R.compress (c:=c) q A (fk.succ.two tk.inc))
    (y.pinOrder A fp) (y.pitch A fp)
  exact (L.both (D.thenDo prev (y.pinOrder F fp) W)).thenDo (y.connect fm F fp hp)
    ((y.pinOrder fm fp).join (y.pinOrder F fp) V) (V.add W)

end Packed

end UnitaryQFT.Preprocessing.Wired.Printer
