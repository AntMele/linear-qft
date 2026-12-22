import UnitaryQFT.Printer.Transmit
import UnitaryQFT.Compact.Reverse
import UnitaryQFT.Encoder.Traffic

/-! Even table addresses dispatch a query to the fixed finite graph program. The first coordinate includes the full width so that its bit length pays for the run. -/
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

def HasGraph (S : Frame) (t : Encoder.Reader) : Prop :=
  ∀ i p (x : Fin (Encoder.width t (p+1))) (k : Fin 1024),
    S.bank i (2*Encoder.width t (p+1)) (1024*x.val+k.val) = (neighbor t p x k).val

theorem HasGraph.pull (q : HasGraph S t) (l : Along T S r) : HasGraph T t := by
  intro i p x k
  rw [← l.tables]
  exact q _ _ _ _

theorem FastNat.width (t : Encoder.Reader) (f : FastNat S k) (s : Tiny S k) :
    FastNat S (fun i => Encoder.width t (k i)) :=
  (FastNat.const S 2).power ((FastNat.const S t.start).add ((FastNat.const S 2).mul f))
    ((Tiny.const S t.start).add ((Tiny.const S 2).product s))

theorem FastNat.slots (N : Compact.Network) (f : FastNat S k) (s : Tiny S k) :
    FastNat S (fun i => N.slotsAt (k i)) := f.width N.reader s

theorem FastNat.steps (N : Compact.Network) (f : FastNat S k) :
    FastNat S (fun i => N.steps (k i)) :=
  ((FastNat.const S N.reader.start).add ((FastNat.const S 2).mul f.succ)).succ

theorem Tiny.steps (N : Compact.Network) (s : Tiny S k) :
    Tiny S (fun i => N.steps (k i)) :=
  ((Tiny.const S N.reader.start).add ((Tiny.const S 2).product s.inc)).inc

theorem FastNat.charge (N : Compact.Network) (f : FastNat S k) (s : Tiny S k)
    (fw : FastNat S w) : FastNat S (fun i => N.charge (k i) (w i)) :=
  ((f.slots N s).mul (.const S (Compact.rate 1024 N.bits))).mul (((f.steps N).add fw).succ)

theorem HasGraph.access (q : HasGraph S N.reader) (f : FastNat S k) (s : Tiny S k) :
    Access S (fun i => N.ports (k i)) := by
  have large := f.succ.slots N s.inc
  have small := f.slots N s
  refine ⟨large,small,.const S 1024,⟨?_⟩⟩
  intro T r l j hj
  apply Fast.byValue
  let x := (FastNat.const T 2).mul (large.pull l)
  let y := ((FastNat.const T 1024).mul hj.fst.val).add hj.snd.val
  have e : (fun i => T.bank i (2*N.slotsAt (k (r i)+1)) (1024*(j i).1.val+(j i).2.val)) =
      (fun i => (N.ports (k (r i)) (j i).1 (j i).2).val) := by
    funext i
    refine ((q.pull l) i (k (r i)) (j i).1 (j i).2).trans ?_
    simp [Compact.Network.ports,Encoder.fill]
  rw [← e]
  apply x.read y
  rw [e]
  exact (small.pull l).bits.le (fun i => (Fin.isLt _).le)

theorem CompactCharge (N : Compact.Network) (u w : ℕ) {j k : ℕ} (hj : j ≤ k) :
    2*N.charge (u+j) w ≤ 2*N.charge (u+k) w := by
  apply Nat.mul_le_mul_left
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [← Nat.add_assoc]
    have := N.tail_charge (u+k) w
    omega

end UnitaryQFT.Preprocessing.Wired.Printer
