import UnitaryQFT.Printer.ProductWires

/-! Adding two rows, negating a row and changing the grouping require a bounded number of passes over the corresponding words. -/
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

theorem Plans.sumPlan (x : Plans S g φ) (y : Plans S h ψ) (e : Indexing S u) (fs : FastNat S s) :
    Plans S (fun i => g i+h i+268*(u i).count*(s i+1))
      (fun i => Arguments.sumPlan (u i) (s i) (φ i) (ψ i)) := by
  have E := e.count.mul fs
  apply ((x.pair y).chain (Plans.arrayPlus fs e)
    ((e.bits fs).join (e.bits fs) E) (E.add E)).mono
  intro i
  ring_nf
  omega

theorem Plans.negPlan (x : Plans S g φ) (e : Indexing S u) (fs : FastNat S s) :
    Plans S (fun i => g i+602*(u i).count*(s i+1))
      (fun i => Arguments.negPlan (u i) (s i) (φ i)) := by
  apply (x.chain (Plans.negRows fs e) (e.bits fs) (e.count.mul fs)).mono
  intro i
  ring_nf
  omega

variable {f : ∀ i, Net (I i ⊕ I i) (J i)}

theorem Plans.component {y : ∀ i, Plan (A i) (V (J i) (s i))}
    {j : ∀ i, I i → I i ⊕ I i} (l : Plans S g y) (a : Flows S none s h f)
    (e : Indexing S u) (b : Indexing S v) (fs : FastNat S s) (w : Map S j) :
    Plans S (fun i => g i+(8*(u i).count+(v i).count+133*h i)*(s i+1))
      (fun i => Arguments.component (u i) (v i) (s i) (f i) (y i) (j i)) := by
  have L := l.chain (a.back (by decide)) (b.bits fs) (b.count.mul fs)
  have E := e.sum e
  apply (L.chain (Plans.part fs e w) (E.bits fs) (E.count.mul fs)).mono
  intro i
  simp only [Net.fee,Index.sum]
  ring_nf
  omega

theorem Plans.combined (x : Plans S g φ) (y : Plans S h ψ)
    (a : Flows S none s b f) (e : Indexing S u) (fs : FastNat S s) :
    Plans S (fun i => g i+h i+(16*(u i).count+133*b i)*(s i+1))
      (fun i => Arguments.combined (u i) (s i) (f i) (φ i) (ψ i)) := by
  have F := e.count.mul fs
  have E := e.sum e
  have L := (x.pair y).chain (Plans.glue fs e e)
    ((e.bits fs).join (e.bits fs) F) (F.add F)
  apply (L.chain (a.go (by decide)) (E.bits fs) (E.count.mul fs)).mono
  intro i
  simp only [Net.fee,Index.sum]
  ring_nf
  omega

theorem Indexing.switches (e : Indexing S u) :
    Order S (fun i => Arguments.switches (u i)) :=
  ⟨⟨fun h _ j => e.order.back.on h j.fst⟩,
   ⟨fun h _ j => (e.order.go.on h j).pair (Fast.trivial _)⟩⟩

end UnitaryQFT.Preprocessing.Wired.Printer
