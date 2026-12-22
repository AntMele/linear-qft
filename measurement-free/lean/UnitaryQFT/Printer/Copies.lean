import UnitaryQFT.Printer.LayerSeed

/-! Reusing a circuit for different rows pays for each visit and the assignment of the physical wires. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}
  {u : S → Calibration.Cuts} {gs : ∀ i, List (Gate (s i+w i+a i))}

variable {I : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Key (I i)]

theorem Generates.one (z : Generates S g c) {j : ∀ i, I i} (hj : Fast S j) :
    Generates S g (fun i => Layer.one (j i) (c i)) := by
  unfold Layer.one
  apply Generates.view (z.left (fun i => {k // k ≠ j i} → A i))
  exact Map.elim ⟨fun l _ x => (hj.pull l).pair x⟩ ⟨fun _ _ x => x.fst.subtype.pair x.snd⟩

theorem Generates.spreadAt (z : Generates S g c) (fg : FastNat S g) (fk : FastNat S k)
    {f : ∀ i, Fin (k i) → I i} (hf : Map S f) :
    Generates S (fun i => k i*g i) (fun i => Layer.spreadAt (f i) (c i)) := by
  unfold Layer.spreadAt
  apply Generates.pool fk z.aux fg
  exact fun l _ j => (z.pull l).one (hf.on l j)

theorem Generates.repeatAt (z : Generates S g c) (fg : FastNat S g) (fn : FastNat S n) :
    Generates S (fun i => n i*g i) (fun i => Layer.repeatAt (n i) (c i)) :=
  z.spreadAt fg fn (Map.refl S _)

end UnitaryQFT.Preprocessing.Wired.Printer
