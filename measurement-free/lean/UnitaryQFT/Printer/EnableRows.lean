import UnitaryQFT.Printer.GroupTag
import UnitaryQFT.Printer.Triples
import UnitaryQFT.Pivots.Enabled

/-! The group tag and the three binary images determine the mask of eligible rows. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {I J K : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (K i)]
    {u : ∀ i, Index (I i)} {v : ∀ i, Index (J i)} {z : ∀ i, Index (K i)}
    {c : ∀ i, Net (I i) (J i)} {t : ∀ i, Net (J i) (K i)}
    {x : ∀ i, Net (I i) (K i)} {dir : Option Bool}
open Pivots Encoding.Sparse
variable {M : ∀ i, Matrix (J i) (I i) ℤ} {j₀ : S → Fin 3}


omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem mapTri (S : Frame) (I : S → Type) [∀ i, Key (I i)] :
    Map S (fun i => (tri (I i)).toFun) := by
  let e (j : Fin 3) := (Map.const I (Fast.constant S j)).pair (Map.refl _ I)
  exact (e 0).elim ((e 1).elim (e 2))

namespace Codes

theorem groupMask (e : Indexing S u) : Codes S (fun i => Pivots.groupMask (u i)) := by
  unfold Pivots.groupMask
  apply Codes.vector e.tripled (.const S 51)
  intro T r l j hj
  apply Codes.meet
  · apply Codes.wire
    exact (((mapTri S I).on l hj).fst.pair (Fast.trivial _)).inl _
  apply Codes.wire
  exact (hj.pair (Fast.trivial _)).inr _

theorem enabled {A : ∀ i, Matrix (J i) (Encoding.Group (I i)) ℤ}
    {y : ∀ i, Net (Groups (I i)) (ThreeRows (J i))}
    (e : Indexing S u) (f : Indexing S v) (q : Flows S none (fun _ => 1) a y)
    (hc : ∀ i, (y i).Prints (allGroups (A i)) (a i)) :
    Codes S (fun i => Pivots.enabled (u i) (v i) (hc i)) := by
  unfold Pivots.enabled
  apply Codes.weaken
  exact ((groupCode e).both (binary e.groups f.tripled q (by decide) hc)).thenDo
    (groupMask f) ((orderLine (.const S 3)).join f.tripled.flags (.const S 3))
    ((FastNat.const S 3).add f.tripled.count)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
