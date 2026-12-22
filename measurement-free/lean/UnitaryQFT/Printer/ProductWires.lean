import UnitaryQFT.Printer.Triples

/-! Row masks and subtraction need one pass over the indicated input rows. -/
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
open Arguments
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {φ : ∀ i, Plan (A i) (V (I i) (s i))} {ψ : ∀ i, Plan (A i) (V (I i) (s i))}

theorem Plans.retain (fs : FastNat S s) (e : Indexing S u) :
    Plans S (fun i => 37*((u i).count*s i))
      (fun i => Arguments.retain (u i) (s i)) := by
  unfold Arguments.retain
  apply Plans.conjunction (e.bits fs) (e.count.mul fs) _ (Map.refl _ _)
  exact ⟨fun _ _ h => h.fst.pair (Fast.trivial _)⟩

theorem Plans.negRows (fs : FastNat S s) (e : Indexing S u) :
    Plans S (fun i => (u i).count*(601*s i+7))
      (fun i => Arguments.negRows (u i) (s i)) := by
  unfold Arguments.negRows debit
  apply Plans.clean
  apply Generates.pool e.count ((FastNat.const S 1).add fs)
    (((FastNat.const S 601).mul fs).add (.const S 7))
  intro T r l j hj
  have B := fs.pull l
  have R := e.order.go.on l hj
  unfold withdraw
  have Y : Map T (fun i => itemRead (A:=Word (s (r i))) ((u (r i)).name (j i))) :=
    ⟨fun h _ p => ((R.pull h).pair p).inr _⟩
  exact (((Plans.fromRead (orderWord _) B Y).act
    (Generates.subtract B) (orderWord _) B).slot R).mono (by intro i; omega)

end UnitaryQFT.Preprocessing.Wired.Printer
