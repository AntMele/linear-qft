import UnitaryQFT.Printer.Pack
import UnitaryQFT.Compact.Build

/-! Padding, cropping and computing the sizes used by the compaction circuit. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open Compact BitPlans
variable {S T U : Frame} {r : T → S} {m n d b k w : S → ℕ}
    {a : ∀ i, Ports (m i) (n i) (d i)}
    {R : S → ℝ} {j : ∀ i, Fin (m i)} {x : ∀ i, Fin (d i)}
open Encoder
variable {N : Compact.Network} {t : Encoder.Reader} {u v : S → ℕ}
variable {c : Compact.Machine}

theorem Codes.pad (u : FastNat S m) (v : FastNat S n) (fw : FastNat S w) :
    Codes S (fun i => padCode (m i) (n i) (w i)) := by
  unfold Codes padCode Code.read
  apply Plans.fromRead (orderRecords v fw) (v.add (v.mul fw))
  apply Map.elim
  · constructor
    intro T r l x t
    apply Fast.branch (P:=fun i => (x i).1.val < m (r i)) (t.fst.val.lt (u.pull l))
    · intro U q h he
      simp only [he,↓reduceDIte]
      exact ((((t.fst.val.pull h).fin he).pair (t.snd.pull h)).inl _).inr _
    · intro U q h he
      simp only [he,↓reduceDIte]
      exact (Fast.constant U false).inl _
  · constructor
    intro T r l x t
    apply Fast.branch (P:=fun i => (x i).1.val < m (r i)) (t.fst.val.lt (u.pull l))
    · intro U q h he
      simp only [he,↓reduceDIte]
      exact ((((t.fst.val.pull h).fin he).pair (t.snd.pull h)).inr _).inr _
    · intro U q h he
      simp only [he,↓reduceDIte]
      exact (Fast.constant U false).inl _

theorem Codes.lift (u : FastNat S m) (v : FastNat S n) :
    Codes S (fun i => liftCode (m i) (n i)) := by
  unfold Codes liftCode Code.read
  apply Plans.fromRead (Indexing.fin v).flags v
  constructor
  intro T r l x t
  apply Fast.branch (P:=fun i => (x i).1.val < m (r i)) (t.fst.val.lt (u.pull l))
  · intro U q h he
    simp only [he,↓reduceDIte]
    exact (((t.fst.val.pull h).fin he).pair (t.snd.pull h)).inr _
  · intro U q h he
    simp only [he,↓reduceDIte]
    exact (Fast.constant U false).inl _

theorem Codes.cut (u : FastNat S m) (h : ∀ i, m i ≤ n i) (fw : FastNat S w) :
    Codes S (fun i => cutCode (h i) (w i)) := by
  unfold Codes cutCode Code.read
  apply Plans.fromRead ((Indexing.fin u).bits fw) (u.mul fw)
  constructor
  intro T r l x t
  exact ((Fast.byValue (v:=fun i => Fin.castLE (h (r i)) (x i).1) t.fst.val).pair t.snd).inr _

theorem FastNat.graphLevel (t : Encoder.Reader) (u : FastNat S m) :
    FastNat S (fun i => Encoder.index t (m i)) :=
  ((((FastNat.const S 2).clog u).succ.sub (.const S t.start)).div (.const S 2))

theorem FastNat.smallLevel (t : Encoder.Reader) (u : FastNat S m) :
    Tiny S (fun i => Encoder.index t (m i)) :=
  (u.bits.clog (fun _ => 2)).inc.le (fun _ => (Nat.div_le_self _ _).trans (Nat.sub_le ..))

theorem FastNat.bottom (c : Compact.Machine) (v : FastNat S n) :
    FastNat S (fun i => c.bottom (n i)) :=
  ((FastNat.const S c.stretch).mul v).graphLevel c.net.reader

theorem FastNat.smallBottom (c : Compact.Machine) (v : FastNat S n) :
    Tiny S (fun i => c.bottom (n i)) :=
  ((FastNat.const S c.stretch).mul v).smallLevel c.net.reader

theorem FastNat.gap (c : Compact.Machine) (u : FastNat S m) (v : FastNat S n) :
    FastNat S (fun i => c.gap (m i) (n i)) :=
  ((u.add ((FastNat.const S c.stretch).mul v)).graphLevel c.net.reader).sub (v.bottom c)

theorem FastNat.smallGap (c : Compact.Machine) (u : FastNat S m) (v : FastNat S n) :
    Tiny S (fun i => c.gap (m i) (n i)) :=
  ((u.add ((FastNat.const S c.stretch).mul v)).smallLevel c.net.reader).le (fun _ => Nat.sub_le ..)

theorem FastNat.size (c : Compact.Machine) (v : FastNat S n) :
    FastNat S (fun i => c.size (n i)) := (v.bottom c).slots c.net (v.smallBottom c)

theorem FastNat.startSize (c : Compact.Machine) (u : FastNat S m) (v : FastNat S n) :
    FastNat S (fun i => c.startSize (m i) (n i)) :=
  ((v.bottom c).add (u.gap c v)).slots c.net ((v.smallBottom c).add (u.smallGap c v))

theorem FastNat.bill (c : Compact.Machine) (u : FastNat S m) (v : FastNat S n) (fw : FastNat S w) :
    FastNat S (fun i => c.bill (m i) (n i) (w i)) :=
  (FastNat.const S 8).mul (((v.bottom c).add (u.gap c v)).charge c.net
    ((v.smallBottom c).add (u.smallGap c v)) fw)

end UnitaryQFT.Preprocessing.Wired.Printer
