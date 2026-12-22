import UnitaryQFT.Printer.SampleKey
import UnitaryQFT.Payloads.Case

/-! The row, mask and extra registers are contiguous in the generated list. -/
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
open Arguments Payloads
variable {E : ∀ i, Sparse.Cell (I i) (I i) (K i) ↪ Fin (n i) × Fin (k i)}
    {D : S → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Key (D i)]
    {idx : ∀ i, Index (D i)} {field : ∀ i, D i → Sparse.Cell (I i) (I i) (K i)}


theorem shiftOrderFast (e : Indexing S u) (f : Indexing S v) (q : Indexing S z)
    (fs : FastNat S s) :
    Order S (fun i => Payloads.shiftOrder (u i) (v i) (z i) (s i)) :=
  f.flags.join ((e.bits fs).join (q.bits fs) (e.count.mul fs)) f.count

theorem caseOrderFast (e : Indexing S u) (f : Indexing S v) (q : Indexing S z)
    (fa : FastNat S a) (fn : FastNat S n) (fk : FastNat S k) (fs : FastNat S s) :
    Order S (fun i => Payloads.caseOrder (u i) (v i) (z i) (a i) (n i) (k i) (s i)) :=
  (orderSelection fa fn fk).join (shiftOrderFast e f q fs)
    ((FastNat.const S 2).add (fa.add (fn.mul fk)))

theorem outputOrderFast (e : Indexing S u) (f : Indexing S v) (q : Indexing S z)
    (fs : FastNat S s) :
    Order S (fun i => Payloads.outputOrder (u i) (v i) (z i) (s i)) :=
  ((e.bits fs).join f.flags (e.count.mul fs)).join (q.bits fs) ((e.count.mul fs).add f.count)

namespace Codes

theorem columnCode (X : Map S (fun i => (E i).toFun)) (e : Indexing S idx)
    (q : Map S field) (J : S → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Key (J i)] (a s : S → ℕ) :
    Codes S (fun i => Payloads.columnCode (O:=J i) (a:=a i) (s:=s i) (E i) (idx i) (field i)) := by
  unfold Payloads.columnCode Codes Code.read
  apply Plans.fromRead e.flags e.count
  constructor
  intro T r l j hj
  have B := X.on l (q.on l hj.fst)
  exact ((((B.fst.pair (B.snd.pair (Fast.trivial T))).inr _).inr _).inl _).inr _

theorem enableCode (fa : FastNat S a) (fs : FastNat S s) (n k : S → ℕ) :
    Codes S (fun i => Payloads.enableCode (J:=I i) (O:=J i) (K:=K i) (a:=a i)
      (n:=n i) (k:=k i) (s:=s i)) := by
  unfold Payloads.enableCode
  apply Codes.weaken
  apply Codes.meet
  · apply Codes.meet
    · apply Codes.wire; exact (((Fast.trivial S).inl _).inl _).inl _
    apply Codes.wire; exact (((Fast.trivial S).inr _).inl _).inl _
  apply Codes.pre (ltConst fa fs) _ (orderWord _) fa
  · exact fun _ _ _ => rfl
  exact ⟨fun _ _ h => (((h.inl _).inr _).inl _).inr _⟩

theorem rejectCode (S : Frame) {I J K : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (K i)] (a s n k : S → ℕ) :
    Codes S (fun i => Payloads.rejectCode (J:=I i) (O:=J i) (K:=K i) (a:=a i)
      (n:=n i) (k:=k i) (s:=s i)) := by
  unfold Payloads.rejectCode
  apply Codes.meet
  · apply Codes.wire; exact (((Fast.trivial S).inl _).inl _).inl _
  apply Codes.inv; apply Codes.wire; exact (((Fast.trivial S).inr _).inl _).inl _

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
