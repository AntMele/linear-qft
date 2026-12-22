import UnitaryQFT.Printer.TicketTests

/-! For each row we choose between the short approximation and the coefficient of a sampled term. -/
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

namespace Blocks

theorem branch {f : ∀ i, A i → ℂ} {z : ∀ i, Block (f i) (g i)}
    {P : S → Prop} [DecidablePred P] (t : Test S P)
    (x : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, P (r i)) → Blocks T (fun i => z (r i)))
    (y : ∀ {T : Frame} {r : T → S}, Along T S r → (∀ i, ¬P (r i)) → Blocks T (fun i => z (r i))) :
    Blocks S z := Generates.branch t (fun h q => (x h q).circuit) (fun h q => (y h q).circuit)

theorem quarters (e : Layout S E) : Blocks S (fun i => Routing.quarters (E i)) := by
  unfold Routing.quarters
  apply Blocks.bound
  apply Blocks.same
  exact midpoint e.order e.width (one S A) (one S A).scaled

theorem negativeHalf (S : Frame) (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] :
    Blocks S (fun i => minusHalf (A i)) := by
  unfold minusHalf
  apply Blocks.bound
  apply Blocks.same
  exact (sign (Codes.fixed (Fast.fixed S true) A)).scaled

theorem coefficient (fs : FastNat S s) (ft : FastNat S t) :
    Blocks S (fun i => coeffBlock (s i) (t i)) := by
  let R := Pins.root S (fun i => Line (s i) (t i))
  let V := Layout.header (fs.add ft)
  unfold coeffBlock
  apply Blocks.bound
  exact (negativeHalf S _).filter (R.snd.fst.project V.order V.width (Codes.activeTickets (fs.add ft)))

theorem mixRow (z : ShortData S p (fun i => s i+t i) h b)
    (fs : FastNat S s) (ft : FastNat S t) :
    Blocks S (fun i => mixBlock (u i)) := by
  let R := Pins.root S (fun i => Line (s i) (t i))
  let C := Layout.header (fs.add ft)
  let V := Layout.line fs ft
  let L := Packed.grid fs ft
  have H := R.snd.fst.project C.order C.width (Codes.ticketCubic S _)
  have W := R.snd.fst.project C.order C.width (Codes.ticketSelected S _)
  have Y := choose V.order V.width H (coefficient fs ft) (quarters V)
  unfold mixBlock
  apply Blocks.bound
  apply Blocks.same
  exact choose V.order V.width W Y (R.fst.act L.order L.width (localPhase (u:=u) z fs ft))

theorem startRow (z : ShortData S p (fun i => s i+t i) h b)
    (fs : FastNat S s) (ft : FastNat S t) (fv : Fast S v) :
    Blocks S (fun i => initialBlock (u i) (v i)) := by
  let R := Pins.root S (fun i => Line (s i) (t i))
  let C := Layout.header (fs.add ft)
  let V := Layout.line fs ft
  let L := Packed.grid fs ft
  have H := R.snd.fst.project C.order C.width (Codes.yes (fs.add ft) fv)
  unfold initialBlock Drawing.basic
  apply Blocks.bound
  apply Blocks.same
  apply choose V.order V.width H (test (Codes.allowed fs ft (.const S D₀) fv))
  apply Pins.act R.fst L.order L.width
  apply Blocks.same
  exact part (u:=u) z fs ft D₀ 0

end Blocks

end UnitaryQFT.Preprocessing.Wired.Printer
