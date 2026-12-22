import UnitaryQFT.Printer.RegisterOrder

/-! Separate the flags, grid data and fresh random bits when allocating wires for the requests. -/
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

theorem Packed.job (fs : FastNat S s) (ft : FastNat S t) :
    Packed S (fun i => Events.codec (s i) (t i)) :=
  (Packed.grid fs ft).prod (Packed.bool S)

namespace Layout

theorem jobs (fn : FastNat S n) (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => jobPins (n i) (p i) (s i) (t i)) := by
  let V := (word fp).pair (Packed.job fs ft).pins
  exact (flags fn).pair (V.rows fn)

theorem ledger (fn : FastNat S n) (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => ledgerPins (n i) (p i) (s i) (t i)) :=
  (jobs fn fp fs ft).pair (roll fn fp fs ft)

theorem pixel (fp : FastNat S p) (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => pixelPins (p i) (s i) (t i)) :=
  (bool S).pair ((Packed.job fs ft).pins.pair ((draw fp fs ft).pair (bool S)))

theorem pad (fp : FastNat S p) (tp : Tiny S p) :
    Layout S (fun i => wordOrder (3*2^p i)) :=
  word ((FastNat.const S 3).mul (fp.two tp))

theorem run (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p) (tp : Tiny S p)
    (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => runPins (m i) (n i) (p i) (s i) (t i)) :=
  (task fm fn fp fs ft).pair (pad fp tp)

theorem invoice (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p) (tp : Tiny S p)
    (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => invoicePins (m i) (n i) (p i) (s i) (t i)) :=
  (descriptors fm (fs.add ft)).pair ((ledger fn fp fs ft).pair (pad fp tp))

theorem input (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p) (tp : Tiny S p)
    (fs : FastNat S s) (ft : FastNat S t) :
    Layout S (fun i => inputPins (m i) (n i) (p i) (s i) (t i)) :=
  (returned fm fs ft).pair (invoice fm fn fp tp fs ft)

end Layout

end UnitaryQFT.Preprocessing.Wired.Printer
