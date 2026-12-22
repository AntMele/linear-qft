import UnitaryQFT.Printer.TicketTests
import UnitaryQFT.Printer.SampleAverage

/-! Each occupied slot reads a tagged digit. The remaining requests have constant data. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ}
open BitPlans Replicate
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {p w J L : S → ℕ} {l : ∀ i, Codec (A i) (a i)} {x : ∀ i, Codec (B i) (b i)}
    {c : Compact.Machine}

open Drawing
variable {s t j w₁ : S → ℕ}
open Strips
variable {D₀ : ℕ} {u : ∀ i, Strips.Ready (p i) (s i+t i) (h i) (b i) D₀}
open Routing Events
variable {E : ∀ i, Pos (A i) ≃ Fin (a i)} {F : ∀ i, Pos (B i) ≃ Fin (b i)}
variable {v : S → Fin 3}

namespace Codes

theorem slotRequest {j : ∀ i, Fin (Select.slots (w i))}
    (fn : FastNat S n) (fp : FastNat S p) (fw : FastNat S w)
    (s t : S → ℕ) (hj : Fast S j) :
    Codes S (fun i => slotQuery (n i) (p i) (w i) (s i) (t i) (j i)) := by
  let R := Pins.root S (fun i => Ledger (n i) (p i) (s i) (t i))
  have Z := Codes.number (fun i => Ledger (n i) (p i) (s i) (t i)) (.const S 0) fw
  apply Codes.branch (P:=fun i => (j i).val < n i) (hj.val.lt fn)
  · intro T r l h
    let a (i : T) : Fin (n (r i)) := ⟨_,h i⟩
    have H : Fast T a := Fast.byValue (hj.val.pull l)
    let L := R.pull l
    let X := (L.snd.idx H).fst
    let B := (Layout.bool T).pair (Layout.bool T)
    have C := (L.fst.fst.idx H).flag.meet X.fst.flag
    have P := X.snd.snd.project (orderWord _) (fp.pull l) (liftWidth (fp.pull l) (fw.pull l))
    have U := Codes.select (orderWord _) (fw.pull l) C P (Z.pull l)
    simp only [slotQuery,dif_pos (h _)]
    apply Codes.weaken
    apply Codes.same
    exact (Codes.fixed (Fast.fixed T true) _).both
      ((Z.pull l).both ((X.snd.fst.read B.order B.width).both U))
  intro T r l h
  simp only [slotQuery,dif_neg (h _)]
  apply Codes.weaken
  apply Codes.same
  have E := Codes.fixed (Fast.fixed T false) (fun i => Ledger (n (r i)) (p (r i)) (s (r i)) (t (r i)))
  exact (Codes.fixed (Fast.fixed T true) _).both ((Z.pull l).both ((E.both E).both (Z.pull l)))

theorem lookupJobs (q : HasGraph S c.net.reader)
    (fn : FastNat S n) (fp : FastNat S p) (fw : FastNat S w) (tw : Tiny S w)
    (s t h : S → ℕ) (hw : ∀ i, Window c (n i) (p i) (w i))
    (d : DataAccess S (fun i => Routing.constants (p i) (s i+t i) (h i)) w (fun _ => 0)) :
    Codes S (fun i => lookupCode (h i) (s i) (t i) (hw i)) := by
  let N := fw.capacitySlots tw
  let V : Layout S (fun i => Digits.cellOrder (w i)) := ⟨fw.digitWidth,Order.digit fw⟩
  let W := V.rows N
  unfold lookupCode
  apply Codes.weaken
  apply Codes.thenDo _ _ W.order W.width
  · apply Codes.gather (Indexing.fin N) V.order V.width ((FastNat.const S 2400).mul (fp.add fw).succ)
    intro T r l j hj
    exact slotRequest (fn.pull l) (fp.pull l) (fw.pull l) _ _ hj
  apply HasGraph.table (c:=c) q d.1 d.2 N fw (.const S 0) (.const S 0) fw tw
    fw.smallCut tw.smallCut (fw.quota tw)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
