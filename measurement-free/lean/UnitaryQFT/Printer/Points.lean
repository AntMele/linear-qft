import UnitaryQFT.Printer.MergeReplies
import UnitaryQFT.Printer.RawSeed
import UnitaryQFT.Drawing.Fixed

/-! Read the grid coordinates directly and compare them a word at a time. -/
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

theorem Packed.grid (fs : FastNat S s) (ft : FastNat S t) :
    Packed S (fun i => gridCodec (s i) (t i)) := (Packed.plain fs).prod (Packed.plain ft)

namespace Codes

theorem canvas (fs : FastNat S s) (ft : FastNat S t) :
    Codes S (fun i => Drawing.canvas (s i) (t i)) := by
  unfold Drawing.canvas
  apply Codes.weaken
  apply Codes.meet
  · apply Codes.pre (Codes.before fs) _ (orderBoth fs) (fs.add fs)
    constructor
    intro T r l j hj
    apply Fast.inr
    apply Fast.either hj
    · intro U q z v hv he; simp only [he,Sum.elim_inl]; exact (hv.inl _).inr _
    · intro U q z v hv he; simp only [he,Sum.elim_inr]; exact (hv.inl _).inl _
  apply Codes.pre (Codes.before ft) _ (orderBoth ft) (ft.add ft)
  constructor
  intro T r l j hj
  apply Fast.inr
  apply Fast.either hj
  · intro U q z v hv he; simp only [he,Sum.elim_inl]; exact (hv.inr _).inr _
  · intro U q z v hv he; simp only [he,Sum.elim_inr]; exact (hv.inr _).inl _

variable {u v : ∀ i, Fin (j i)}

theorem insideGrid (fs : FastNat S s) (ft : FastNat S t) (hu : Fast S u) :
    Codes S (fun i => Drawing.inBox (s i) (t i) (u i)) := by
  let V := Packed.grid fs ft
  unfold Drawing.inBox
  apply Codes.weaken
  apply Codes.pre (canvas fs ft) _ (V.order.join V.order V.width) (V.width.add V.width)
  constructor
  intro T r l x hx
  apply Fast.inr
  apply Fast.either hx
  · intro U q z a ha he; simp only [he,Sum.map_inl,id_eq]; exact ha.inl _
  · intro U q z a ha he; simp only [he,Sum.map_inr]; exact ((hu.pull (l.comp z)).pair ha).inr _

theorem gridRank (fs : FastNat S s) (ft : FastNat S t) (hu : Fast S u) :
    Codes S (fun i => rankCode (s i) (t i) (u i)) := by
  let V := Packed.grid fs ft
  unfold rankCode Codes Code.read
  apply Plans.fromRead (orderWord _) V.width
  exact ⟨fun l _ a => (((hu.pull l).pair (V.order.back.on l a)).inr _).inr _⟩

theorem compareGrid (fs : FastNat S s) (ft : FastNat S t) (hu : Fast S u) (hv : Fast S v) :
    Codes S (fun i => Drawing.compare (s i) (t i) (u i) (v i)) := by
  apply Codes.branch (P:=fun i => u i < v i) (hu.val.lt hv.val)
  · intro T r l h
    simp only [Drawing.compare,dif_pos (h _)]
    apply Codes.weaken
    apply Codes.same
    exact (gridRank (fs.pull l) (ft.pull l) (hu.pull l)).earlier
      (gridRank (fs.pull l) (ft.pull l) (hv.pull l)) ((fs.add ft).pull l)
  intro T r l h
  simp only [Drawing.compare,dif_neg (h _)]
  apply Codes.weaken
  apply Codes.same
  exact Codes.fixed (.fixed T true) _

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
