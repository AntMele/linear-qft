import UnitaryQFT.Printer.CheckFields

/-! The same embedding reads every field in the padded panel. A zero test accounts for the unused cells. -/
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

variable {D : S → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Key (D i)]
  {E : ∀ i, Sparse.Cell (I i) (J i) (K i) ↪ Fin (n i) × Fin (k i)}

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] in
theorem Map.bitsRead {φ : ∀ i, D i → Sparse.Cell (I i) (J i) (K i)}
    (x : Map S (fun i => (E i).toFun)) (y : Map S φ) (a : S → ℕ) :
    Map S (fun i => Code.bitsRead (a:=a i) (E i) (φ i)) := by
  constructor
  intro T r l j hj
  have B := x.on l (y.on l hj.fst)
  exact ((B.fst.pair (B.snd.pair (Fast.trivial _))).inl _).inr _ |>.inr _

set_option maxHeartbeats 800000 in
theorem Codes.verify (e : Indexing S u) (f : Indexing S v) (q : Indexing S z)
    (fn : FastNat S n) (fk : FastNat S k) (fs : FastNat S s) (ft : FastNat S w)
    (fa : FastNat S a) (fd : FastNat S d)
    (hn : ∀ i, (Code.cellIndex (u i) (v i) (z i)).count ≤ n i*k i)
    (hd : ∀ i, n i*k i < 2 ^ d i) :
    Codes S (fun i => Code.verify (u i) (v i) (z i) (s i) (w i) (a i) (d i) (hn i) (hd i)) := by
  have Y := e.cellIndex f q
  have X := Y.layout (hn:=hn) fk
  unfold Code.verify
  apply Codes.weaken
  apply Codes.meet
  · apply Codes.pre (Codes.padding Y fn fk hn) _ (orderPanel fn fk) (fn.mul fk)
    · exact fun _ _ _ => rfl
    exact ⟨fun _ _ h => ((h.inl _).inr _).inr _⟩
  · let E' := fun i => Code.layoutOf (Code.cellIndex (u i) (v i) (z i)) (hn i)
    have hc := fun i => Code.cellSize (u i) (v i) (z i)
    refine Codes.fields (A:=fun i => CheckData (n i) (k i) (a i) (J i)) e f q fa fs ft fd
      (W:=fun _ => Prod.fst) (H:=fun _ x => x.2.2)
      (rw:=fun _ x => Sum.inr (Sum.inl x)) (rh:=fun _ x => Sum.inr (Sum.inr (Sum.inr x)))
      ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) (fun i => Code.bits_use (a:=a i) (E' i) Sum.inl)
      (fun i => Code.bits_use (a:=a i) (E' i) (fun x => .inr (Sum.inl x))) (fun _ _ _ => rfl)
      (fun i => Code.bits_use (a:=a i) (E' i) (fun x => .inr (Sum.inr (Sum.inl x))))
      (fun i => Code.bits_use (a:=a i) (E' i) (fun x => .inr (Sum.inr (Sum.inr x))))
      (fun i => by have := hc i; specialize hn i; specialize hd i; omega)
      (fun i => by have := hc i; specialize hn i; specialize hd i; omega)
      (fun i => by have := hc i; specialize hn i; specialize hd i; omega)
    · exact ⟨fun _ _ h => (h.inl _).inr _⟩
    · apply Map.bitsRead (E:=E') X _ a
      exact Map.inl S _ _
    · apply Map.bitsRead (E:=E') X _ a
      exact ⟨fun _ _ h => (h.inl _).inr _⟩
    · exact ⟨fun _ _ h => ((h.inr _).inr _).inr _⟩
    · apply Map.bitsRead (E:=E') X _ a
      exact ⟨fun _ _ h => ((h.inl _).inr _).inr _⟩
    · apply Map.bitsRead (E:=E') X _ a
      exact ⟨fun _ _ h => ((h.inr _).inr _).inr _⟩

end UnitaryQFT.Preprocessing.Wired.Printer
