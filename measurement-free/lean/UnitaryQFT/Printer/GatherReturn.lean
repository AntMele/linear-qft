import UnitaryQFT.Printer.GatherSplit

/-! One join per output row combines the odd and even contributions. -/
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

namespace Reduction

theorem inside (y : Reduction S R x C) (q : HasGraph S c.net.reader) (L : Packed S l)
    (fm : FastNat S m) (fp : FastNat S p) (fk : FastNat S k) (tk : Tiny S k)
    (prev : Codes S (fun i => collectCode (R i) c (l i) (x i) (C i) (p i) (k i) (c.size (2^k i)))) :
    Codes S (fun i => insideCode (R i) c (l i) (x i) (C i) (m i) (k i) (p i)
      (collectCode (R i) c (l i) (x i) (C i) (p i) (k i) (c.size (2^k i)))) := by
  let V := y.codec
  have B := fk.two tk
  have N := B.size c
  have W := fm.add (N.add N)
  have Z := L.pinOrder fm fp
  have D := L.pitch fm fp
  unfold insideCode
  apply Codes.weaken
  apply Codes.thenDo _ (y.back (c:=c) q fm B) ((Indexing.fin fm).flags.join (V.arr _) fm)
    (fm.add (N.mul V.width))
  apply Codes.both
  · apply Codes.thenDo _ (L.marks fm fp (L.down fm fp)) Z D
    unfold Codes Code.read; apply Plans.fromRead Z D; sum_addresses
  apply Codes.thenDo _ prev (L.bus V N _ fp) ((L.pitch N fp).add (N.mul V.width))
  apply Codes.both
  · apply Codes.thenDo _ (L.midway (c:=c) q fm fp fk tk) Z D
    unfold Codes Code.read; apply Plans.fromRead Z D; sum_addresses
  apply Codes.pre (y.adjacent fm N) _ (V.arr _) (W.mul V.width)
  · exact fun _ _ _ => rfl
  sum_addresses

theorem layer (y : Reduction S R x C) (q : HasGraph S c.net.reader) (L : Packed S l)
    (fm : FastNat S m) (fp : FastNat S p) (hp : ∀ i, 0 < p i) (fk : FastNat S k) (tk : Tiny S k)
    (prev : Codes S (fun i => collectCode (R i) c (l i) (x i) (C i) (p i) (k i) (c.size (2^k i)))) :
    Codes S (fun i => collectCode (R i) c (l i) (x i) (C i) (p i) (k i+1) (m i)) := by
  let V := y.codec
  have N := (fk.two tk).size c
  have W := fm.add (N.add N)
  have D := fm.mul V.width
  have Z := V.arr m
  rw [show (fun i => collectCode (R i) c (l i) (x i) (C i) (p i) (k i+1) (m i)) = _ from
    funext (fun i => collectCode.eq_2 (R i) c (l i) (x i) (C i) (p i) (m i) (k i))]
  apply Codes.weaken
  apply Codes.thenDo (L.split (c:=c) V q fm fp hp fk tk) _ (L.bus V fm _ fp)
    ((L.pitch fm fp).add (W.mul V.width))
  exact ((y.inside (c:=c) q L fm fp fk tk prev).both (y.tail L fm N fp hp)).thenDo
    (y.joinRows fm) (Z.join Z D) (D.add D)

end Reduction

end UnitaryQFT.Preprocessing.Wired.Printer
