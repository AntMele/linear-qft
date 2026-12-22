import UnitaryQFT.Printer.GapEvents

/-! Generate each tape cell in order. The address map omits the cell that is being written. -/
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

theorem Map.follow {X Y Z : S → Type} [∀ i, Key (X i)] [∀ i, Key (Y i)] [∀ i, Key (Z i)]
    {e : ∀ i, X i ≃ Y i} {f : ∀ i, Y i ≃ Z i} (v : Map S (fun i => ⇑(e i)))
    (w : Map S (fun i => ⇑(f i))) : Map S (fun i => ⇑((e i).trans (f i))) :=
  v.thenMap w

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] in
theorem Map.exposeCell {j : ∀ i, Fin (m i)} (u : Fast S j) :
    Map S (fun i => ⇑(Gaps.exposeW (A:=A i) (B:=B i) (j i))) := by
  unfold Gaps.exposeW slotW
  apply Map.follow (orderAssoc S _ _ _).go
  apply Map.follow
  · exact (Map.refl S _).sum (Map.flipSum S _ _)
  apply Map.follow (orderAssoc S _ _ _).back
  apply Map.follow (orderAssoc S _ _ _).go
  apply Map.sum (Map.refl S _)
  unfold reinsert
  exact ((Map.const _ u).pair (Map.refl S _)).elim
    ⟨fun _ _ h => h.fst.subtype.pair h.snd⟩

namespace Codes

theorem gapTape (fm : FastNat S m) (fw : FastNat S w) :
    Codes S (fun i => Gaps.tapeCode (m i) (w i)) := by
  let V := (FastNat.const S 38000).mul fw.succ
  let P := ((FastNat.const S 9).mul V).add ((FastNat.const S 7).mul fw)
  unfold Gaps.tapeCode Gaps.build Codes
  apply Plans.clean
  apply Generates.pool fm.succ P P
  intro T r l j hj
  unfold Gaps.fill
  exact ((gapCell (fw.pull l) hj).write (orderWord _) (fw.pull l)).view (Map.exposeCell hj)

theorem gapResult (fm : FastNat S m) (fw : FastNat S w) :
    Codes S (fun i => Gaps.resultCode (m i) (w i)) := by
  unfold Gaps.resultCode
  apply Codes.both
  · unfold Codes Code.read
    apply Plans.fromRead (orderWord _) fw
    exact ⟨fun l _ j => ((Fast.byValue (fm.pull l)).pair j).inr _⟩
  apply Codes.vector (Indexing.fin fm)
    (((FastNat.const S 7).mul fw).add ((FastNat.const S 34000).mul fw.succ))
  intro T r l j hj
  apply Codes.pre (isZero (fw.pull l)) _ (orderWord _) (fw.pull l)
  · exact fun _ _ _ => rfl
  have V : Fast T (fun i => (j i).castSucc) := ⟨hj.quick,hj.bound⟩
  exact ⟨fun q _ x => ((V.pull q).pair x).inr _⟩

theorem gap (fm : FastNat S m) (fw : FastNat S w) :
    Codes S (fun i => Gaps.code (m i) (w i)) := by
  let V := (Layout.word fw).rows fm.succ
  unfold Gaps.code
  apply Codes.weaken
  apply Codes.same
  exact (gapTape fm fw).thenDo (gapResult fm fw) V.order V.width

theorem rawTicketRows (fm : FastNat S m) (fk : FastNat S k) (fp : FastNat S p) :
    Codes S (fun i => Routing.rawCode (m i) (k i) (p i)) := by
  let V := Layout.gap fm fp.succ
  let Q := (Layout.bits fk).rows fm
  let Y := ((Layout.word fp.succ).pair (Layout.flags fm)).pair Q
  let H := Layout.descriptors fm fk
  let L := Pins.root S (fun i => Events.Coins (m i) (k i) (p i))
  unfold rawCode
  apply Codes.weaken
  apply Codes.thenDo ((L.fst.project V.order V.width (gap fm fp.succ)).both
    (L.snd.read Q.order Q.width)) _ Y.order Y.width
  apply Pins.read _ H.order H.width
  apply Pins.array
  intro T r l j hj
  let J := Pins.root T (fun i => Gaps.Result (m (r i)) (p (r i)+1) × Lottery.Draws (m (r i)) (k (r i)))
  exact (J.fst.snd.idx hj).pair (J.snd.idx hj)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
