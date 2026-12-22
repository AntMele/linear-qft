import UnitaryQFT.Printer.RowSelector
import UnitaryQFT.Printer.BinaryPlan
import UnitaryQFT.Pivots.Skew

/-! Evaluating the change in each selected row uses the same antisymmetric circuit at width one. -/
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


theorem Codes.signal {N : ∀ i, Matrix (J i) (I i) ℤ} {y : ∀ i, Net (I i) (J i)}
    (e : Indexing S u) (f : Indexing S v)
    (q : Flows S none (fun _ => 1) a c) (l : Flows S none (fun _ => 1) b y)
    (hc : ∀ i, (c i).Prints (M i) (a i)) (ht : ∀ i, (y i).Prints (N i) (b i)) :
    Codes S (fun i => Pivots.signalCode (u i) (v i) (hc i) (ht i)) := by
  have B := (Codes.asWords e).pre (x:=fun i => leftRead (A:=I i → Bool) (B:=J i → Bool))
    ⟨fun _ _ h => (h.inl _).inr _⟩ e.flags e.count (fun i => reads_left (I i → Bool) (J i → Bool))
  unfold Pivots.signalCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo _ (Codes.asBits e) (e.bits (.const S 1)) (e.count.mul (.const S 1))
  have L : Map S (fun i => (fun j => Sum.inr (Sum.inr j) :
      Read ((I i → Bool) × (J i → Bool)) (J i → Bool))) := ⟨fun _ _ h => (h.inr _).inr _⟩
  exact (B.plan.skew L l q e f (.const S 1)).mono (by intro i; omega)

end UnitaryQFT.Preprocessing.Wired.Printer
