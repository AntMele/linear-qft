import UnitaryQFT.Printer.RowSlots
import UnitaryQFT.Pivots.Fixed

/-! A slot either has a known address or contributes a zero bit. -/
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
variable {π : ∀ i, Pivots.Route (I i) (J i) (d i)}
    {o : ∀ i, I i} {j' : ∀ i, J i} {k' : ∀ i, Fin (d i)}
    {φ : ∀ i, (J i → Bool) → I i → Bool} {z₀ : ∀ i, Code (φ i) (b i)}


namespace Slots

private def probeAt {O : Type} [Fintype O] [DecidableEq O] (v : Option O) :
    Code (fun x : O → Bool => v.elim false x) 6 := by
  cases h : v with
  | none => exact Code.fixed false (O → Bool)
  | some o => exact Code.wire (A:=O → Bool) (o,())

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Key (J i)] in
theorem missing (h : ∀ i, (π i).find (j' i) (k' i) = none) :
    Codes S (fun i => (π i).probeCode (j' i) (k' i)) := by
  have H (i : S) : ((π i).probeCode (j' i) (k' i)).plan =
      (Code.fixed false (I i → Bool)).plan := by
    change (probeAt ((π i).find (j' i) (k' i))).plan = _
    rw [h i]
    rfl
  unfold Codes
  rw [funext H]
  exact (Codes.fixed (Fast.fixed S false) (fun i => I i → Bool)).plan

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Key (J i)] in
theorem found (q : Fast S o) (h : ∀ i, (π i).find (j' i) (k' i) = some (o i)) :
    Codes S (fun i => (π i).probeCode (j' i) (k' i)) := by
  have H (i : S) : ((π i).probeCode (j' i) (k' i)).plan =
      (Code.wire (A:=I i → Bool) (o i,())).plan := by
    change (probeAt ((π i).find (j' i) (k' i))).plan = _
    rw [h i]
    rfl
  unfold Codes
  rw [funext H]
  exact (Codes.wire (A:=fun i => I i → Bool) (q.pair (.trivial _))).plan

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem sendRowFast (h : Fast S j₀) (q : Fast S o) :
    Fast S (fun i => sendRow (j₀ i) (o i)) := by
  apply Fast.branch (P:=fun i => (j₀ i).val = 0) (h.val.eq (.const S 0))
  · intro T r l hr
    have H (i) : j₀ (r i) = 0 := Fin.ext (hr i)
    simp only [sendRow,H,if_true]
    exact (q.pull l).inl _
  intro T r l hr
  apply Fast.branch (P:=fun i => (j₀ (r i)).val = 1) ((h.pull l).val.eq (.const T 1))
  · intro U v m hv
    have H (i) : j₀ (r (v i)) = 1 := Fin.ext (hv i)
    simp only [H]
    exact ((q.pull (l.comp m)).inl _).inr _
  intro U v m hv
  have H (i) : j₀ (r (v i)) = 2 := by have := hr (v i); specialize hv i; omega
  simp only [H]
  exact ((q.pull (l.comp m)).inr _).inr _

end Slots

end UnitaryQFT.Preprocessing.Wired.Printer
