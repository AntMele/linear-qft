import UnitaryQFT.Printer.FieldFeed

/-! Both changes to the registers are controlled by the same selection bits. -/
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
variable {N : ∀ i, Matrix (K i) (I i) ℤ} {net : ∀ i, Net (I i) (K i)}
    {δ : ∀ i, Change (I i) (J i)} {hc : ∀ i, Code (applyChange (δ i)) (b i)}


namespace Codes

theorem shifted (X : Map S (fun i => (E i).toFun)) (q : Indexing S z)
    (fa : FastNat S a) (fs : FastNat S s) :
    Codes S (fun i => Payloads.shifted (O:=J i) (a:=a i) (s:=s i) (E i) (z i)) := by
  let V := fun i => Payloads.Case (I i) (J i) (K i) (a i) (n i) (k i) (s i)
  have W := (keepCode fs fa).pre (x:=fun i => fun p => Sum.inr (Sum.inl (Sum.inr (Sum.inl p))))
    (q:=fun i => fun x : V i => x.1.2.1) ⟨fun _ _ h => (((h.inl _).inr _).inl _).inr _⟩
    (orderWord _) fa (fun _ _ _ => rfl)
  have D := columnCode (E:=E) X q (field:=fun _ j => Sum.inr (Sum.inr (Sum.inr j)))
    ⟨fun _ _ h => ((h.inr _).inr _).inr _⟩ J a s
  have B := Codes.read (t:=fun i => fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))
    (f:=fun i => fun x : V i => x.2.2.2) ⟨fun _ _ h => (((h.inr _).inr _).inr _).inr _⟩
    (q.bits fs) (q.count.mul fs) (fun _ _ _ => rfl)
  exact ((enableCode fa fs n k).both (W.both (D.both B))).plan.chain (maskCode q fs).plan
    (rowOrderFast q fs) ((FastNat.const S 1).add (fs.add (q.count.add (q.count.mul fs))))

theorem changed (X : Map S (fun i => (E i).toFun)) (e : Indexing S u) (f : Indexing S v)
    (fa : FastNat S a) (fs : FastNat S s) (w : Codes S hc) :
    Codes S (fun i => Payloads.changed (a:=a i) (s:=s i) (E i) (u i) (v i) (hc i)) := by
  let V := fun i => Payloads.Case (I i) (J i) (K i) (a i) (n i) (k i) (s i)
  have B := Codes.read (t:=fun i => fun p => Sum.inr (Sum.inr (Sum.inl p)))
    (f:=fun i => fun x : V i => x.2.1) ⟨fun _ _ h => ((h.inl _).inr _).inr _⟩
    f.flags f.count (fun _ _ _ => rfl)
  have C := columnCode (E:=E) X e (Map.inl _ _ _) J a s
  have D := columnCode (E:=E) X e (field:=fun _ j => Sum.inr (Sum.inl j))
    ⟨fun _ _ h => (h.inl _).inr _⟩ J a s
  have Y := (C.both (D.both B)).thenDo w (e.flags.join (e.flags.join f.flags e.count) e.count)
    (e.count.add (e.count.add f.count))
  exact ((enableCode fa fs n k).both (Y.both B)).thenDo (switchCode f) (switchOrderFast f)
    ((FastNat.const S 1).add (f.count.add f.count))

theorem writeFields (X : Map S (fun i => (E i).toFun)) (e : Indexing S u) (f : Indexing S v)
    (q : Indexing S z) (fa : FastNat S a) (fs : FastNat S s)
    (w : Flows S none (fun _ => 1) d net) (hp : ∀ i, (net i).Prints (N i) (d i)) (y : Codes S hc) :
    Codes S (fun i => Payloads.write (a:=a i) (s:=s i) (E i) (u i) (v i) (z i) (hp i) (hc i)) := by
  let V := fun i => Payloads.Case (I i) (J i) (K i) (a i) (n i) (k i) (s i)
  have B := Codes.read (t:=fun i => fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
    (f:=fun i => fun x : V i => x.2.2.1) ⟨fun _ _ h => (((h.inl _).inr _).inr _).inr _⟩
    (e.bits fs) (e.count.mul fs) (fun _ _ _ => rfl)
  exact (switchBits (E:=E) X e q fa fs w hp).plan.pair
    ((B.both (changed (E:=E) X e f fa fs y)).plan.pair (shifted (E:=E) X q fa fs).plan)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
