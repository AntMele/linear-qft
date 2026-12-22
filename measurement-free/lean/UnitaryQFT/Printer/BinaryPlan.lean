import UnitaryQFT.Printer.SampleKey
import UnitaryQFT.Printer.PrintGroups
import UnitaryQFT.Pivots.Binary

/-! Reading and writing the single bit in each register of the binary network. -/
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


namespace Codes

theorem asWords (e : Indexing S u) : Codes S (fun i => Pivots.asWords (u i)) := by
  unfold Pivots.asWords
  apply Codes.weaken
  unfold Codes Code.read
  apply Plans.fromRead (e.bits (.const S 1)) (e.count.mul (.const S 1))
  exact ⟨fun _ _ h => (h.fst.pair (Fast.trivial _)).inr _⟩

theorem asBits (e : Indexing S u) : Codes S (fun i => Pivots.asBits (u i)) := by
  unfold Pivots.asBits Codes Code.read
  apply Plans.fromRead e.flags e.count
  exact ⟨fun _ _ h => (h.fst.pair (Fast.constant _ (0:Fin 1))).inr _⟩

theorem binary (e : Indexing S u) (f : Indexing S v)
    (y : Flows S dir (fun _ => 1) n c) (hd : dir ≠ some false)
    (hc : ∀ i, (c i).Prints (M i) (n i)) :
    Codes S (fun i => Pivots.binary (u i) (v i) (hc i)) := by
  unfold Pivots.binary
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo _ (asBits f) (f.bits (.const S 1)) (f.count.mul (.const S 1))
  apply Codes.thenDo (asWords e) _ (e.bits (.const S 1)) (e.count.mul (.const S 1))
  exact (y.go hd).mono (by intro i; simp [Net.fee]; omega)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
