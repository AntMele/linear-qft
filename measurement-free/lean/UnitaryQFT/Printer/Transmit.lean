import UnitaryQFT.Printer.Jobs
import UnitaryQFT.Compact.Move

/-! Printing the operations that move the records along the selected edges. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open Compact BitPlans
variable {S T U : Frame} {r : T → S} {m n d b k w : S → ℕ}
    {a : ∀ i, Ports (m i) (n i) (d i)}
    {R : S → ℝ} {j : ∀ i, Fin (m i)} {x : ∀ i, Fin (d i)}
variable {I J E : S → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (E i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (E i)]

theorem Codes.mask {z : ∀ i, E i} {y : ∀ i, I i} (fw : FastNat S w)
    (u : Fast S z) (v : Fast S y) :
    Codes S (fun i => maskCode (w i) (z i) (y i)) := by
  unfold maskCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo _ (Codes.toWord (Indexing.fin fw)) (Indexing.fin fw).flags fw
  apply Codes.vector (Indexing.fin fw) (.const S (6+6+39))
  intro T r l j hj
  apply Codes.meet
  · exact Codes.wire (((u.pull l).pair (Fast.trivial T)).inl _)
  · exact Codes.wire (((v.pull l).pair hj).inr _)

theorem Codes.transmit {z : ∀ i, Index (E i)} {x : ∀ i, E i → I i} {y : ∀ i, E i → J i}
    (fw : FastNat S w) (e : Indexing S z) (u : Map S x) (v : Map S y) :
    Codes S (fun i => transmitCode (w i) (z i) (x i) (y i)) := by
  unfold transmitCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo _ _ (e.bits fw) (e.count.mul fw)
  · apply Codes.gather e (orderWord _) fw ((FastNat.const S 500).mul fw)
    intro T r l j hj
    exact Codes.mask (fw.pull l) hj (u.on l hj)
  · unfold Codes
    apply Plans.distribute fw e v
    intro T r l j hj
    exact ⟨fun z _ t => ((hj.pull z).pair t).inr _⟩

theorem orderRecords (fm : FastNat S m) (fw : FastNat S w) :
    Order S (fun i => Compact.order (m i) (w i)) :=
  (Indexing.fin fm).flags.join ((Indexing.fin fm).bits fw) fm

namespace Access

theorem used (q : Access S a) : Codes S (fun i => Compact.used (a i)) := by
  have one := FastNat.const S 1
  have E := q.index.flags
  have L := (Indexing.fin q.left).bits one
  have H := Indexing.fin q.right
  have W := q.left.mul q.degree
  unfold Compact.used
  apply Codes.weaken
  apply Codes.map _ _ (H.bits one) (q.right.mul one) H.flags q.right
  · exact fun _ _ _ => rfl
  · apply Codes.thenDo _ (Codes.transmit one q.index (x:=fun _ => Prod.fst) ⟨fun _ _ t => t.fst⟩ q.address)
      (E.join L W) (W.add (q.left.mul one))
    apply Codes.weaken
    unfold Codes Code.read
    apply Plans.fromRead (E.join L W) (W.add (q.left.mul one))
    apply Map.elim
    · exact ⟨fun _ _ t => t.inr _⟩
    · exact ⟨fun _ _ _ => (Fast.constant _ true).inl _⟩
  · exact ⟨fun _ _ t => (t.fst.pair (Fast.constant _ (0 : Fin 1))).inr _⟩

theorem move (q : Access S a) (v : FastNat S b) (h : ∀ i, Valid (a i) (b i) (R i))
    (fk : FastNat S k) (tk : Tiny S k) (fw : FastNat S w) :
    Codes S (fun i => moveCode (a i) (b i) (h i) (k i) (w i)) := by
  have E := q.index.flags
  have L := Indexing.fin q.left
  have W := q.left.mul q.degree
  unfold moveCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo _ _ (E.join (L.bits fw) W) (W.add (q.left.mul fw))
  · apply Codes.both
    · apply Codes.pre (q.route v h fk tk) _ L.flags q.left
      exact ⟨fun _ _ t => (t.inl _).inr _⟩
    · unfold Codes Code.read
      apply Plans.fromRead (L.bits fw) (q.left.mul fw)
      exact ⟨fun _ _ t => (t.inr _).inr _⟩
  · apply Codes.both _ (Codes.transmit fw q.index ⟨fun _ _ t => t.fst⟩ q.address)
    apply Codes.pre q.used _ E W
    exact ⟨fun _ _ t => (t.inl _).inr _⟩
end Access

end UnitaryQFT.Preprocessing.Wired.Printer
