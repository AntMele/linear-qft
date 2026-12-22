import UnitaryQFT.Printer.Graph

/-! The program prints the levels in increasing order and reuses the gate list for the preceding level. -/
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
variable {g : S → ℕ} {f : ∀ i, Marks (n i) × Words (u i) (w i) → Words (n i) (w i)}
  {y : ∀ i, Code (f i) (g i)}

theorem Access.reverse (q : Access S a) (v : FastNat S b) (h : ∀ i, Valid (a i) (b i) (R i))
    (fk : FastNat S k) (tk : Tiny S k) (fw : FastNat S w) (fu : FastNat S u)
    (hu : ∀ i, u i ≤ m i) (c : Codes S y) :
    Codes S (fun i => reverseStep (a i) (b i) (h i) (k i) (w i) (hu i) (y i)) := by
  have E := q.index.flags
  have L := Indexing.fin q.left
  have H := Indexing.fin q.right
  have W := q.left.mul q.degree
  have P := (q.route v h fk tk).pre (D:=fun i => Marks (m i) × Words (u i) (w i))
    (q:=fun _ => Prod.fst) (x:=fun _ j => Sum.inr (Sum.inl j))
    ⟨fun _ _ t => (t.inl _).inr _⟩ L.flags q.left (fun _ _ _ => rfl)
  unfold reverseStep
  apply Codes.weaken
  apply Codes.thenDo _ _ (E.join (H.bits fw) W) (W.add (q.right.mul fw))
  · apply Codes.both P
    apply Codes.thenDo _ c (H.flags.join ((Indexing.fin fu).bits fw) q.right) (q.right.add (fu.mul fw))
    apply Codes.both (P.thenDo q.used E W)
    unfold Codes Code.read
    apply Plans.fromRead ((Indexing.fin fu).bits fw) (fu.mul fw)
    exact ⟨fun _ _ t => (t.inr _).inr _⟩
  · exact Codes.transmit fw q.index q.address ⟨fun _ _ t => t.fst⟩

namespace HasGraph

theorem pack (q : HasGraph S N.reader) (fw : FastNat S w) (fu : FastNat S u)
    (su : Tiny S u) (fv : FastNat S v) (sv : Tiny S v) :
    Codes S (fun i => N.packCode (w i) (u i) (v i)) := by
  have G := (FastNat.const S 2).mul ((fu.add fv).charge N (su.add sv) fw)
  have L := fu.slots N su
  apply Codes.iterate (z:=fun i j => N.packCode (w i) (u i) j)
    (u:=fun i j => Compact.order (N.slotsAt (u i+j)) (w i))
    (v:=fun i _ => Compact.order (N.slotsAt (u i)) (w i))
    fv sv G.bits (fun _ _ h => CompactCharge N _ _ h) (Budget.id S _)
  · intro T r l j fj hj
    have H := ((fu.pull l).add fj).slots N (((su.add sv).pull l.toOver).le
      (fun i => Nat.add_le_add_left (hj i) _))
    exact ⟨H.add (H.mul (fw.pull l)),orderRecords H (fw.pull l),
      (L.add (L.mul fw)).pull l,(orderRecords L fw).pull l⟩
  · simp only [Compact.Network.packCode]
    apply Codes.weaken
    unfold Codes Code.read
    apply Plans.fromRead (orderRecords L fw) (L.add (L.mul fw))
    exact ⟨fun _ _ t => t.inr _⟩
  · intro T r l j fj hj prev
    simp only [Compact.Network.packCode]
    apply Codes.weaken
    apply Codes.same
    have f := (fu.pull l).add fj
    have s : Tiny T (fun i => u (r i)+j i) :=
      ((su.add sv).pull l.toOver).le (fun i => Nat.add_le_add_left (hj i).le _)
    have H := f.slots N s
    exact (((q.pull l).access (N:=N) f s).move (.const T N.bits) (fun _ => N.valid _)
      (f.steps N) (Tiny.steps N s) (fw.pull l)).thenDo prev (orderRecords H (fw.pull l))
        (H.add (H.mul (fw.pull l)))

theorem reply (q : HasGraph S N.reader) (fw : FastNat S w) (fu : FastNat S u)
    (su : Tiny S u) (fv : FastNat S v) (sv : Tiny S v) :
    Codes S (fun i => N.replyCode (w i) (u i) (v i)) := by
  have G := (FastNat.const S 2).mul ((fu.add fv).charge N (su.add sv) fw)
  have L := fu.slots N su
  apply Codes.iterate (z:=fun i j => N.replyCode (w i) (u i) j)
    (u:=fun i j => joinOrder (Code.lineOrder (N.slotsAt (u i+j))) ((Index.fin (N.slotsAt (u i))).bits (w i)))
    (v:=fun i j => (Index.fin (N.slotsAt (u i+j))).bits (w i))
    fv sv G.bits (fun _ _ h => CompactCharge N _ _ h) (Budget.id S _)
  · intro T r l j fj hj
    have H := ((fu.pull l).add fj).slots N (((su.add sv).pull l.toOver).le
      (fun i => Nat.add_le_add_left (hj i) _))
    exact ⟨H.add ((L.mul fw).pull l), (Indexing.fin H).flags.join
      (((Indexing.fin L).bits fw).pull l) H,H.mul (fw.pull l),(Indexing.fin H).bits (fw.pull l)⟩
  · simp only [Compact.Network.replyCode]
    apply Codes.weaken
    unfold Codes Code.read
    apply Plans.fromRead ((Indexing.fin L).bits fw) (L.mul fw)
    exact ⟨fun _ _ t => (t.inr _).inr _⟩
  · intro T r l j fj hj prev
    simp only [Compact.Network.replyCode]
    apply Codes.weaken
    apply Codes.same
    have f := (fu.pull l).add fj
    have s : Tiny T (fun i => u (r i)+j i) :=
      ((su.add sv).pull l.toOver).le (fun i => Nat.add_le_add_left (hj i).le _)
    apply ((q.pull l).access (N:=N) f s).reverse (.const T N.bits) (fun _ => N.valid _)
      (f.steps N) (Tiny.steps N s) (fw.pull l) (L.pull l) _ prev

end HasGraph

end UnitaryQFT.Preprocessing.Wired.Printer
