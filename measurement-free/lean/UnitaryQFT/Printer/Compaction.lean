import UnitaryQFT.Printer.Padding

/-! Both directions of compaction have one uniform printer for all three dimensions. -/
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

theorem HasGraph.forward (q : HasGraph S c.net.reader) (fm : FastNat S m)
    (fn : FastNat S n) (fw : FastNat S w) :
    Codes S (fun i => c.forward (m i) (n i) (w i)) := by
  have H := fm.startSize c fn
  unfold Compact.Machine.forward
  apply Codes.weaken
  exact (Codes.pad fm H fw).thenDo
    (q.pack (N:=c.net) fw (fn.bottom c) (fn.smallBottom c) (fm.gap c fn) (fm.smallGap c fn))
    (orderRecords H fw) (H.add (H.mul fw))

theorem HasGraph.reverse (q : HasGraph S c.net.reader) (fm : FastNat S m)
    (fn : FastNat S n) (fw : FastNat S w) :
    Codes S (fun i => c.reverse (m i) (n i) (w i)) := by
  have H := fm.startSize c fn
  have L := fn.size c
  have W := (Indexing.fin L).bits fw
  unfold Compact.Machine.reverse
  apply Codes.weaken
  apply Codes.thenDo _ (Codes.cut fm (fun i => c.first (m i) (n i)) fw)
    ((Indexing.fin H).bits fw) (H.mul fw)
  apply Codes.thenDo _ (q.reply (N:=c.net) fw (fn.bottom c) (fn.smallBottom c)
    (fm.gap c fn) (fm.smallGap c fn)) ((Indexing.fin H).flags.join W H) (H.add (L.mul fw))
  apply Codes.both
  · apply Codes.pre (Codes.lift fm H) _ (Indexing.fin fm).flags fm
    · exact fun _ _ _ => rfl
    · exact ⟨fun _ _ t => (t.inl _).inr _⟩
  · unfold Codes Code.read
    apply Plans.fromRead W (L.mul fw)
    exact ⟨fun _ _ t => (t.inr _).inr _⟩

end UnitaryQFT.Preprocessing.Wired.Printer
