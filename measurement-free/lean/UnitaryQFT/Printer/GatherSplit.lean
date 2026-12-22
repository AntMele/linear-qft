import UnitaryQFT.Printer.GatherTail

/-! The reverse pass recomputes the locations produced by the replication tree. -/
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


namespace Packed

theorem plainRows (y : Packed S l) (fm : FastNat S m) (fp : FastNat S p) :
    Codes S (fun i => plainCode (l i) (m i) (p i)) := by
  unfold plainCode Codes Code.read
  exact Plans.fromRead (y.pinOrder fm fp) (y.pitch fm fp) ⟨fun _ _ h => h.inr _⟩

theorem midway (y : Packed S l) (q : HasGraph S c.net.reader) (fm : FastNat S m)
    (fp : FastNat S p) (fk : FastNat S k) (tk : Tiny S k) :
    Codes S (fun i => midCode (l i) c (m i) (k i) (p i)) :=
  (y.down fm fp).thenDo (((Packed.plain fp).prod y).compress (c:=c) q fm (fk.two tk))
    (y.pinOrder fm fp) (y.pitch fm fp)

theorem split (Y : Packed S l) (V : Packed S x) (q : HasGraph S c.net.reader)
    (fm : FastNat S m) (fp : FastNat S p) (hp : ∀ i, 0 < p i)
    (fk : FastNat S k) (tk : Tiny S k) :
    Codes S (fun i => splitCode c (l i) (x i) (m i) (k i) (p i)) := by
  have B := fk.succ.two tk.inc
  have N := (fk.two tk).size c
  have H := B.size c
  have W := fm.add (N.add N)
  have L := Y.pitch fm fp
  have D := Y.pitch N fp
  have Z := Y.pinOrder fm fp
  have P := Y.pinOrder N fp
  have sub := (Y.midway (c:=c) q fm fp fk tk).thenDo (Y.tree (c:=c) q fp hp fk tk) P D
  have A := ((Y.plainRows fm fp).both sub).thenDo (Y.connect fm N fp hp) (Z.join P L) (L.add D)
  unfold splitCode
  apply Codes.weaken
  apply Codes.both
  · unfold Codes Code.read; apply Plans.fromRead Z L; sum_addresses
  apply Codes.thenDo _ (V.answer (c:=c) q W B) ((Indexing.fin W).flags.join (V.arr _) W)
    (W.add (H.mul V.width))
  apply Codes.both
  · apply Codes.thenDo _ (Y.marks W fp A) Z L
    unfold Codes Code.read; apply Plans.fromRead Z L; sum_addresses
  unfold Codes Code.read
  apply Plans.fromRead (V.arr _) (H.mul V.width)
  sum_addresses

end Packed

end UnitaryQFT.Preprocessing.Wired.Printer
