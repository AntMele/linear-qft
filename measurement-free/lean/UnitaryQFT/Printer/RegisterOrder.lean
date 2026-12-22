import UnitaryQFT.Printer.ShortPhases
import UnitaryQFT.Printer.Pins
import UnitaryQFT.Routing.Generate

/-! A layout supplies the width of a register and both directions of its wire order. -/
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

structure Layout (S : Frame) {A : S → Type} [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    {a : S → ℕ} (e : ∀ i, Pos (A i) ≃ Fin (a i)) : Prop where
  width : FastNat S a
  order : Order S e

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem Packed.pins (e : Packed S l) : Layout S (fun i => (l i).pins) := ⟨e.width,e.order⟩

namespace Layout

theorem bool (S : Frame) : Layout S (fun _ => boolOrder) := ⟨.const S 1,orderBool S⟩

theorem word (fa : FastNat S a) : Layout S (fun i => wordOrder (a i)) := ⟨fa,orderWord _⟩

theorem flags (fa : FastNat S a) : Layout S (fun i => Code.lineOrder (a i)) :=
  ⟨fa,(Indexing.fin fa).flags⟩

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem pull (y : Layout S E) (e : Along T S r) : Layout T (fun i => E (r i)) :=
  ⟨y.width.pull e,y.order.pull e⟩

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] in
theorem pair (y : Layout S E) (v : Layout S F) :
    Layout S (fun i => joinOrder (E i) (F i)) :=
  ⟨y.width.add v.width,y.order.join v.order y.width⟩

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem rows (y : Layout S E) (fm : FastNat S m) :
    Layout S (fun i => Routing.array (m i) (E i)) :=
  ⟨fm.mul y.width,(Order.refl _ _).arr y.order y.width⟩

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem triple (y : Layout S E) :
    Layout S (fun i => triPins (E i)) := y.pair (y.pair y)

theorem cell (fk : FastNat S k) :
    Layout S (fun i => cellPins (k i)) :=
  (bool S).pair (word fk.succ)

theorem bits (fk : FastNat S k) :
    Layout S (fun i => bitPins (k i)) :=
  (bool S).pair (cell fk).triple

theorem header (fk : FastNat S k) :
    Layout S (fun i => Routing.header (k i)) :=
  (bool S).pair (bits fk)

theorem descriptors (fm : FastNat S m) (fk : FastNat S k) :
    Layout S (fun i => rowsPins (m i) (k i)) :=
  (header fk).rows fm

theorem gap (fm : FastNat S m) (fw : FastNat S w) :
    Layout S (fun i => gapPins (m i) (w i)) :=
  (word fw).pair ((word fw).rows fm)

theorem coins (fm : FastNat S m) (fk : FastNat S k) (fp : FastNat S p) :
    Layout S (fun i => coinsPins (m i) (k i) (p i)) :=
  (gap fm fp.succ).pair ((bits fk).rows fm)

theorem grid (fm : FastNat S m) (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => gridPins (m i) (s i) (t i)) :=
  (Packed.grid fs ft).pins.rows fm

theorem tags (fp : FastNat S p) :
    Layout S (fun i => digitPins (p i)) :=
  ((bool S).pair (bool S)).pair (word fp)

theorem pick (fp : FastNat S p) :
    Layout S (fun i => pickPins (p i)) :=
  (bool S).pair (tags fp)

theorem draw (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => drawPins (p i) (s i) (t i)) :=
  (pick fp).pair (Packed.grid fs ft).pins

theorem roll (fn : FastNat S n) (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => rollPins (n i) (p i) (s i) (t i)) :=
  (draw fp fs ft).rows fn

theorem reports (fn : FastNat S n) (fk : FastNat S k) :
    Layout S (fun i => reportPins (n i) (k i)) :=
  (Packed.report fk).pins.rows fn

theorem key (fm : FastNat S m) (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => keyPins (m i) (s i) (t i)) :=
  (grid fm fs ft).pair (descriptors fm (fs.add ft))

theorem task (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => taskPins (m i) (n i) (p i) (s i) (t i)) :=
  (key fm fs ft).pair (roll fn fp fs ft)

theorem returned (fm : FastNat S m) (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => returnedPins (m i) (s i) (t i)) :=
  (key fm fs ft).pair (reports (fm.mul (.const S 3)) (fs.add ft))

theorem line (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => linePins (s i) (t i)) :=
  (Packed.grid fs ft).pins.pair ((header (fs.add ft)).pair (reports (.const S 3) (fs.add ft)))

end Layout

end UnitaryQFT.Preprocessing.Wired.Printer
