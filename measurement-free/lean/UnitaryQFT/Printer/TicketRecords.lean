import UnitaryQFT.Printer.EventOrder

/-! The three fields use the same generator, with a choice of one out of three locations. -/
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
open Routing Events
variable {E : ∀ i, Pos (A i) ≃ Fin (a i)} {F : ∀ i, Pos (B i) ≃ Fin (b i)}

variable {v : S → Fin 3}

theorem Fast.sameIndex {n : S → ℕ} {a b : ∀ i, Fin (n i)} (u : Fast S a) (v : Fast S b) :
    Test S (fun i => a i = b i) := by
  simpa only [Test,Fin.ext_iff] using u.val.eq v.val

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] in
theorem Pins.component {x : ∀ i, Wires (A i) (Lottery.Tr (B i))} (y : Pins S x)
    (fv : Fast S v) : Pins S (fun i => Routing.component (x i) (v i)) := by
  unfold Pins Routing.component
  apply Map.branch (P:=fun i => v i = 0) (fv.sameIndex (Fast.constant S 0))
  · intro T r l h
    simp only [if_pos (h _)]
    exact (y.pull l).fst
  intro T r l h
  simp only [if_neg (h _)]
  apply Map.branch (P:=fun i => v (r i) = 1) ((fv.pull l).sameIndex (Fast.constant T 1))
  · intro U q z hh
    simp only [if_pos (hh _)]
    exact (y.pull (l.comp z)).snd.fst
  intro U q z hh
  simp only [if_neg (hh _)]
  exact (y.pull (l.comp z)).snd.snd

namespace Codes

theorem packTicket (fk : FastNat S k) : Codes S (fun i => Routing.packCode (k i)) := by
  let V := Pins.root S (fun i => Lottery.Cell (k i))
  unfold Routing.packCode
  apply Codes.weaken
  apply Codes.same
  exact V.fst.flag.both (Codes.select (orderWord _) fk.succ V.fst.flag
    (V.snd.word fk.succ) (Codes.number _ (.const S 0) fk.succ))

theorem canonTicket (fk : FastNat S k) : Codes S (fun i => Routing.canonCode (k i)) := by
  let V := Pins.root S (fun i => Lottery.Bits (k i))
  let C := Layout.cell fk
  let L := C.triple
  have P (j : Fin 3) := (V.snd.component (Fast.constant S j)).project C.order C.width (packTicket fk)
  have off := (Codes.fixed (Fast.fixed S false) (fun i => Lottery.Bits (k i))).both
    (Codes.number _ (.const S 0) fk.succ)
  have H := (Codes.fixed (Fast.fixed S true) _).both (V.snd.fst.snd.word fk.succ)
  unfold Routing.canonCode
  apply Codes.weaken
  apply Codes.same
  exact V.fst.flag.both (Codes.select L.order L.width V.fst.flag ((P 0).both ((P 1).both (P 2)))
    (H.both (off.both off)))

theorem ticket (fk : FastNat S k) (fv : Fast S v) :
    Codes S (fun i => Routing.recordCode (k i) (v i)) := by
  let V := Pins.root S (fun i => Descriptor (k i))
  let B := Layout.bits fk
  let C := Layout.cell fk
  let H := (Pins.root S (fun i => Lottery.Bits (k i))).snd.component fv
  have P := (V.snd.project B.order B.width (canonTicket fk)).thenDo
    (H.read C.order C.width) B.order B.width
  unfold recordCode
  apply Codes.weaken
  apply Codes.same
  exact Codes.select C.order C.width V.fst.flag P
    ((Codes.fixed (Fast.fixed S false) _).both (Codes.number _ (.const S 0) fk.succ))

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
