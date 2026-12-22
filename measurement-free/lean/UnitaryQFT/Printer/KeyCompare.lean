import UnitaryQFT.Printer.PickRecords
import UnitaryQFT.Order.CompareLayer

/-! Generating a single comparison layer, with the key locations given by a wire map. -/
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
open BitPlans Wired.Order
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {u v w q t : S → ℕ} {o : ∀ i, Pos (A i) ≃ Fin (a i)} {z : ∀ i, Pos (B i) ≃ Fin (b i)}

open UnitaryQFT.Encoding Batch Voting.Sort
variable {key : ∀ i, A i → Word (q i)} {read : ∀ i, Read (A i) (Word (q i))}
  {j : ∀ i, Fin (n i)}
theorem Fast.lo (hj : Fast S j) : Fast S (fun i => L (j i)) :=
  Fast.byValue hj.val

theorem Fast.hi (hj : Fast S j) (fn : FastNat S n) : Fast S (fun i => R (j i)) :=
  Fast.byValue (fn.add hj.val)

theorem Codes.cross (h : ∀ i, Reads (read i) (key i)) (t : Map S read) (fq : FastNat S q)
    (fn : FastNat S n) (hj : Fast S j) :
    Codes S (fun i => crossing (h i) (j i)) := by
  unfold crossing
  apply Codes.weaken
  apply Codes.earlier _ _ fq
  · unfold Codes Code.read
    apply Plans.fromRead (orderWord _) fq
    apply Map.access _ t
    exact ⟨fun s _ x => (((hj.hi fn).pull s).pair x).inr _⟩
  · unfold Codes Code.read
    apply Plans.fromRead (orderWord _) fq
    apply Map.access _ t
    exact ⟨fun s _ x => ((hj.lo.pull s).pair x).inr _⟩

theorem Codes.layer (p : Order S o) (fa : FastNat S a) (h : ∀ i, Reads (read i) (key i))
    (t : Map S read) (fq : FastNat S q) (fn : FastNat S n) :
    Codes S (fun i => layerCode (o i) (h i) (n i)) := by
  have E := p.array fa n
  have W := fn.mul fa
  have C := (FastNat.const S 6).mul fa
  have J := (((((FastNat.const S 1214).mul fq.succ).add C).add C).add
    ((FastNat.const S 2042).mul fa)).succ
  unfold layerCode
  apply Codes.weaken
  apply Codes.thenDo _ (Codes.splice p fa fn) (E.join E W) (W.add W)
  apply Codes.both
  · apply Codes.gather (Indexing.fin fn) p fa J
    intro T r l j hj
    apply Codes.select (p.pull l) (fa.pull l) (Codes.cross (fun i => h (r i)) (t.pull l)
      (fq.pull l) (fn.pull l) hj)
    · unfold Codes Code.read
      exact Plans.fromRead (p.pull l) (fa.pull l)
        ⟨fun s _ x => (((hj.hi (fn.pull l)).pull s).pair x).inr _⟩
    · unfold Codes Code.read
      exact Plans.fromRead (p.pull l) (fa.pull l) ⟨fun s _ x => ((hj.lo.pull s).pair x).inr _⟩
  · apply Codes.gather (Indexing.fin fn) p fa J
    intro T r l j hj
    apply Codes.select (p.pull l) (fa.pull l) (Codes.cross (fun i => h (r i)) (t.pull l)
      (fq.pull l) (fn.pull l) hj)
    · unfold Codes Code.read
      exact Plans.fromRead (p.pull l) (fa.pull l) ⟨fun s _ x => ((hj.lo.pull s).pair x).inr _⟩
    · unfold Codes Code.read
      exact Plans.fromRead (p.pull l) (fa.pull l)
        ⟨fun s _ x => (((hj.hi (fn.pull l)).pull s).pair x).inr _⟩

end UnitaryQFT.Preprocessing.Wired.Printer
