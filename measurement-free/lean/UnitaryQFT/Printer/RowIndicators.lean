import UnitaryQFT.Printer.CheckFields

/-! The row test uses the first field of the panel. Its count and its validity check use the same ordering of the selected rows. -/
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
open Encoding.Sparse
variable {w : S → ℕ} {l : S → ℕ} {A : S → Type} [∀ i, Reg (A i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Key (Pos (A i))]
variable {E : ∀ i, Sparse.Cell (I i) (J i) (K i) ↪ Fin (n i) × Fin (k i)}
    {rows : ∀ i, Finset (I i) → Finset (J i)}
    {c₀ : ∀ i, Code (rowIndicators (rows i)) (b i)}
    {c₁ : ∀ i, Code (rowList (m:=m i) (a:=a i) (E i) (rows i)) (b i)}

namespace Codes

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] in
theorem firstField (x : Map S (fun i => (E i).toFun)) (e : Indexing S u) :
    Codes S (fun i => Code.firstField (E i) (u i)) := by
  unfold Code.firstField Codes
  apply Plans.fromRead e.flags e.count
  constructor
  intro T r l j hj
  have B := x.on l (hj.fst.inl _)
  exact (B.fst.pair (B.snd.pair (Fast.trivial _))).inr _

theorem seedRows (x : Map S (fun i => (E i).toFun)) (e : Indexing S u)
    (fn : FastNat S n) (fk : FastNat S k) (a m : S → ℕ) (y : Codes S c₀) :
    Codes S (fun i => Code.seedRows (E i) (u i) (a i) (m i) (c₀ i)) := by
  unfold Code.seedRows
  apply Codes.weaken
  apply Codes.same
  exact ((seedGroups a fn fk m).thenDo (firstField (E:=E) x e)
    (orderPanel fn fk) (fn.mul fk)).thenDo y e.flags e.count

omit [∀ i, Key (I i)] [∀ i, Key (K i)] in
theorem seedHeight (f : Indexing S v) (fm : FastNat S m) (y : Codes S c₁) :
    Codes S (fun i => Code.seedHeight (E i) (v i) (c₁ i)) := by
  unfold Code.seedHeight
  apply Codes.weaken
  apply Codes.same
  exact y.thenDo (count f fm.countWidth) f.flags f.count

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
