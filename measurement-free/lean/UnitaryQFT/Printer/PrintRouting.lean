import UnitaryQFT.Printer.RegisterRead

/-! The full generator for the correction on a pair of short intervals uses one prepared table and two short constants. -/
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

theorem Codes.keys (fm : FastNat S m) (fs : FastNat S s) (ft : FastNat S t) (fp : FastNat S p) :
    Codes S (fun i => keyCode (m i) (s i) (t i) (p i)) := by
  let V := Layout.grid fm fs ft
  let W := Layout.coins fm (fs.add ft) fp
  let R := Pins.root S (fun i => Boxes (m i) (s i) (t i) × Events.Coins (m i) (s i+t i) (p i))
  unfold keyCode
  apply Codes.weaken
  exact (R.fst.read V.order V.width).both
    (R.snd.project W.order W.width (rawTicketRows fm (fs.add ft) fp))

theorem Blocks.sampleRows (z : ShortData S p (fun i => s i+t i) h b)
    (q : HasGraph S c.net.reader) (fm : FastNat S m) (fp : FastNat S p) (tp : Tiny S p)
    (fs : FastNat S s) (ft : FastNat S t)
    (da : DataAccess S (fun i => Routing.constants (p i) (s i+t i) (h i))
      (fun i => p i+Routing.shift c J₀) (fun _ => 0)) :
    Blocks S (fun i => pickBlock (f i) (u i)) := by
  let N := FastNat.eventSlots c (.const S J₀) (Tiny.const S J₀) fp tp
  let R := Pins.root S (fun i => Routing.Key (m i) (s i) (t i))
  let V := Layout.descriptors fm (fs.add ft)
  let W := Layout.roll N fp fs ft
  let L := Layout.pad fp tp
  have H := Codes.eligible fm (fs.add ft) fp tp (.const S D₀) (fun i => (f i).grid) (fun i => (f i).rows)
  have P := runJobs (u:=u) (f:=f) z q fm fp tp fs ft da
  unfold pickBlock
  apply Blocks.bound
  exact ((P.average L.order L.width).average W.order W.width).filter (R.snd.project V.order V.width H)

theorem Blocks.sampleJobs (z : ShortData S p (fun i => s i+t i) h b)
    (q : HasGraph S c.net.reader) (fm : FastNat S m) (fp : FastNat S p) (tp : Tiny S p)
    (fs : FastNat S s) (ft : FastNat S t)
    (da : DataAccess S (fun i => Routing.constants (p i) (s i+t i) (h i))
      (fun i => p i+Routing.shift c J₀) (fun _ => 0)) :
    Blocks S (fun i => branchBlock (f i) (u i)) := by
  let R := Pins.root S (fun i => Boxes (m i) (s i) (t i) × Events.Coins (m i) (s i+t i) (p i))
  let W := Layout.coins fm (fs.add ft) fp
  let V := Layout.key fm fs ft
  have P := sampleRows (u:=u) (f:=f) z q fm fp tp fs ft da
  have H := R.snd.project W.order W.width (Codes.validBits fm (fs.add ft) fp)
  unfold branchBlock
  apply Blocks.bound
  exact ((P.pull (Codes.keys fm fs ft fp) V.order V.width).filter H).average W.order W.width

theorem Generates.routing (z : ShortData S p (fun i => s i+t i) h b)
    (q : HasGraph S c.net.reader) (fm : FastNat S m) (fp : FastNat S p) (tp : Tiny S p)
    (fs : FastNat S s) (ft : FastNat S t)
    (da : DataAccess S (fun i => Routing.constants (p i) (s i+t i) (h i))
      (fun i => p i+Routing.shift c J₀) (fun _ => 0))
    (hd : D₀ ≤ J₀) (hb : ∀ i, 2 ≤ b i) :
    Generates S (fun i => Routing.factor c J₀ D₀ * 2^p i)
      (fun i => Routing.build (f i) (u i) hd (hb i)) := by
  let V := Layout.grid fm fs ft
  have W := Blocks.ordinaryBatch (u:=u) z fm fp fs ft
  have Y := Blocks.sampleJobs (u:=u) (f:=f) z q fm fp tp fs ft da
  exact ((Blocks.midpoint V.order V.width W Y).amp V.order V.width).circuit.mono
    (fun i => (f i).linear D₀)

end UnitaryQFT.Preprocessing.Wired.Printer
