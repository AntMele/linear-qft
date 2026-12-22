import UnitaryQFT.Printer.SlotReplies
import UnitaryQFT.Printer.Invoice
import UnitaryQFT.Printer.TicketValidity

/-! Print the table lookups once for the whole batch and combine their answers with the acceptance test. -/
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
variable {J₀ : ℕ} {f : ∀ i, Routing.Fits c J₀ (m i) (p i) (s i) (t i)}

namespace Blocks

theorem readRegister (z : ShortData S p (fun i => s i+t i) h b)
    (q : HasGraph S c.net.reader) (fn : FastNat S n) (fp : FastNat S p)
    (fs : FastNat S s) (ft : FastNat S t) (fw : FastNat S w) (tw : Tiny S w)
    (da : DataAccess S (fun i => Routing.constants (p i) (s i+t i) (h i)) w (fun _ => 0))
    (hw : ∀ i, Window c (n i) (p i) (w i)) :
    Blocks S (fun i => registerRead (hw i) (u i)) := by
  let V := Layout.ledger fn fp fs ft
  let W := V.pair (Layout.flags (fw.capacitySlots tw))
  let L := (Pins.root S _).read V.order V.width
  have H := Codes.lookupJobs (c:=c) q fn fp fw tw s t h hw da
  unfold registerRead
  apply Blocks.bound
  exact (slots (hw:=hw) (u:=u) z fn fp fs ft).pull (L.both H) W.order W.width

theorem contribution (z : ShortData S p (fun i => s i+t i) h b)
    (q : HasGraph S c.net.reader) (fm : FastNat S m) (fn : FastNat S n) (fp : FastNat S p)
    (tp : Tiny S p) (fs : FastNat S s) (ft : FastNat S t) (fw : FastNat S w) (tw : Tiny S w)
    (da : DataAccess S (fun i => Routing.constants (p i) (s i+t i) (h i)) w (fun _ => 0))
    (hw : ∀ i, Window c (n i) (p i) (w i)) (hk : ∀ i, s i+t i < p i)
    (hm : ∀ i, m i ≤ 2^p i) (hn : ∀ i, n i ≤ 2^(2*p i)) :
    Blocks S (fun i => contributionBlock (hw i) (u i) (hk i) (hm i) (hn i)) := by
  let V := Layout.ledger fn fp fs ft
  let R := Pins.root S (fun i => Invoice (m i) (n i) (p i) (s i) (t i))
  have L := readRegister (u:=u) (c:=c) z q fn fp fs ft fw tw da hw
  have K := Codes.invoice fm fn fp tp fs ft z.width hk hm hn (fun i => (u i).width)
  unfold contributionBlock
  apply Blocks.bound
  apply Blocks.same
  exact (R.snd.fst.act V.order V.width L).filter K

theorem runJobs (z : ShortData S p (fun i => s i+t i) h b)
    (q : HasGraph S c.net.reader) (fm : FastNat S m) (fp : FastNat S p) (tp : Tiny S p)
    (fs : FastNat S s) (ft : FastNat S t)
    (da : DataAccess S (fun i => Routing.constants (p i) (s i+t i) (h i))
      (fun i => p i+Routing.shift c J₀) (fun _ => 0)) :
    Blocks S (fun i => runBlock (f i) (u i)) := by
  let N := FastNat.eventSlots c (.const S J₀) (Tiny.const S J₀) fp tp
  let W := fp.add (.const S (Routing.shift c J₀))
  let H := tp.add (Tiny.const S (Routing.shift c J₀))
  let L := Layout.input fm N fp tp fs ft
  have A := factors (u:=u) z fm fp fs ft
  have B := contribution (u:=u) (c:=c) z q fm N fp tp fs ft W H da
    (fun i => (f i).table) (fun i => (f i).grid) (fun i => (f i).rows) (fun i => (f i).capacity)
  have V := Codes.dispatch (f:=f) q fm fp tp fs ft (.const S J₀) (Tiny.const S J₀)
  unfold runBlock
  apply Blocks.bound
  apply Blocks.same
  exact ((A.onFirst _).prod (B.onSecond _)).pull V L.order L.width

end Blocks

end UnitaryQFT.Preprocessing.Wired.Printer
