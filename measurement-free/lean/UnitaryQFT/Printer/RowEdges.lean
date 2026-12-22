import UnitaryQFT.Printer.RowProbe

/-! A remainder locates the row, and a quotient locates its slot within the row. -/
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


open Arguments

theorem FastNat.edges (R : Encoder.Reader) (fn : FastNat S n) (hn : ∀ i, 0 < n i) :
    Slots S (fun i => Pivots.edges R (hn i)) := by
  let L := fun i => Encoder.span R (n i)
  have fL : FastNat S L := fn.span R
  let N := fun i => Encoder.output R (2*L i)
  have fN : FastNat S N := ((FastNat.const S 2).mul fL).output R
  have P : Map S (fun i => (Pivots.residues R (hn i)).send) :=
    ⟨fun l _ j => Fast.byValue (j.val.mod (fL.pull l))⟩
  let W (b : Fin 3) := (Map.const (fun i => Fin (N i)) (Fast.constant S b)).pair
    ((Map.const (fun i => Fin (N i)) (Fast.fixed S true)).pair P)
  refine ⟨.const S (Pivots.slots R), (W 1).elim ((W 2).elim (W 0)),?_,?_⟩
  · constructor
    intro T r l j hj
    exact Fast.byValue (((mapTri S (fun i => Fin (N i))).on l hj).snd.val.div (fL.pull l))
  intro T r l j k hj hk
  let m := fun i => (j i).2.2.val + L (r i) * (k i).val
  have fm : FastNat T m := hj.snd.snd.val.add ((fL.pull l).mul hk.val)
  apply Codes.branch (P:=fun i => (j i).2.1 = true) hj.snd.fst.test
  · intro U v w hw
    apply Codes.branch (P:=fun i => m (v i) < N (r (v i))) ((fm.pull w).lt (fN.pull (l.comp w)))
    · intro V t u hu
      have A : Fast V (fun i => (j (v (t i))).1 - 1) := by
        apply Fast.byValue
        have E : ∀ i : Fin 3, (i-1).val = (i.val+2)%3 := by decide
        simp only [E]
        exact (((hj.fst.pull (w.comp u)).val.add (.const V 2)).mod (.const V 3))
      have B : Fast V (fun i => (⟨m (v (t i)),hu i⟩ : Fin (N (r (v (t i)))))) :=
        .byValue (fm.pull (w.comp u))
      apply Slots.found (Slots.sendRowFast A B)
      intro i
      change (if (j (v (t i))).2.1 then (Route.cell (N (r (v (t i))))
        (j (v (t i))).2.2 (k (v (t i)))).map (sendRow ((j (v (t i))).1-1)) else none) = _
      rw [if_pos (hw _), Route.cell,dif_pos (hu i)]
      rfl
    intro V t u hu
    apply Slots.missing
    intro i
    change (if (j (v (t i))).2.1 then (Route.cell (N (r (v (t i))))
      (j (v (t i))).2.2 (k (v (t i)))).map (sendRow ((j (v (t i))).1-1)) else none) = _
    rw [if_pos (hw _), Route.cell,dif_neg (hu i)]
    rfl
  intro U v w hw
  apply Slots.missing
  intro i
  simp only [Pivots.edges, Route.tripled, if_neg (hw i)]

end UnitaryQFT.Preprocessing.Wired.Printer
