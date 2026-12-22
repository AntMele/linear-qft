import UnitaryQFT.Printer.Periodic
import UnitaryQFT.Printer.Mean

/-! The printer can use the same test for any attenuation factor whose individual bits are accessible. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}


namespace Generates

theorem attenuate (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    (fn : FastNat S n) (fk : Map S (fun i => (k i).testBit)) :
    Generates S (fun i => 450*n i+65) (fun i => Inner.attenuate (A i) (n i) (k i)) :=
  (((Generates.compare fn (Fast.fixed S false) (Fast.fixed S true) fk).right A).mean fn).mono
    (by intro i; omega)

theorem amplifySize (u : Generates S g c) (E : Order S e) (fm : FastNat S m)
    (hu : ∀ i, (c i).aux ≤ g i) :
    Generates S (fun i => 891*g i+129) (fun i => Wired.amplifyList (e i) (c i)) := by
  apply (u.amplify E fm).mono
  intro i
  have := hu i
  omega

theorem normalize (u : Generates S g c) (E : Order S e) (fm : FastNat S m)
    (hu : ∀ i, Size (c i) (g i)) (fn : FastNat S n) (fk : Map S (fun i => (k i).testBit)) :
    Generates S (fun i => 891*(g i+(450*n i+65))+129)
      (fun i => Inner.normalize (e i) (c i) (n i) (k i)) :=
  (u.seq (attenuate A fn fk)).amplifySize E fm
    (fun i => ((hu i).seq (Inner.attenuate_size (A i) (n i) (k i))).space)

theorem balanced (u : Generates S g c) (E : Order S e) (fm : FastNat S m) :
    Generates S (fun i => g i+(7*g i+m i)) (fun i => Inner.balanced (e i) (c i)) :=
  (u.seq ((u.adj.right A).hide E fm)).mono (by intro i; omega)

theorem correct (u : Generates S g c) (E : Order S e) (fm : FastNat S m)
    (hu : ∀ i, Size (c i) (g i)) (fn : FastNat S n) (fk : Map S (fun i => (k i).testBit)) :
    Generates S (fun i => 500000*(g i+m i+n i+1))
      (fun i => Inner.correct (e i) (c i) (n i) (k i)) :=
  ((u.balanced E fm).normalize E fm (fun i => Inner.balanced_size (e i) (hu i))
    fn fk).mono (by intro i; omega)

end Generates

end UnitaryQFT.Preprocessing.Wired.Printer
