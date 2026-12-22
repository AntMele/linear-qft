import UnitaryQFT.Printer.PrintPhase

/-! The short product list is read directly from the seed pages. Wires after the two inputs are initialized to zero. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}

variable {gs : ∀ i, List (Gate (n i))} {y : ∀ i, Circuit (Shift (s i))}

theorem orderBit (n : S → ℕ) : Order S (fun i => bitOrder (n i)) :=
  ⟨⟨fun _ _ h => h.fst⟩,⟨fun _ _ h => h.pair (Fast.trivial _)⟩⟩

theorem orderBoth (fs : FastNat S s) : Order S (fun i => bothOrder (s i)) :=
  orderFinSum fs _

theorem Map.rawWires (fs : FastNat S s) (n : S → ℕ) :
    Map S (fun i => Wired.rawWires (s i) (n i)) := by
  constructor
  intro T r l j hj
  apply Fast.branch (P:=fun i => (j i).1.val < s (r i)) (hj.fst.val.lt (fs.pull l))
  · intro U q z h
    simp only [Wired.rawWires,dif_pos (h _)]
    apply Fast.inr
    apply Fast.inl
    exact Fast.byValue (hj.fst.val.pull z)
  · intro U q z h
    have H := hj.fst.val.pull z
    have F := fs.pull (l.comp z)
    apply Fast.branch (P:=fun i => (j (q i)).1.val < 2*s (r (q i)))
      (H.lt ((FastNat.const U 2).mul F))
    · intro V w d b
      simp only [Wired.rawWires,dif_neg (h _),dif_pos (b _)]
      apply Fast.inr
      apply Fast.inr
      exact Fast.byValue ((H.sub F).pull d)
    · intro V w d b
      simp only [Wired.rawWires,dif_neg (h _),dif_neg (b _)]
      exact (Fast.fixed _ false).inl _

theorem Generates.raw (fs : FastNat S s) (fn : FastNat S n) (l : Lists S g gs) :
    Generates S (fun i => g i+49*n i) (fun i => Wired.raw (s i) (gs i)) :=
  (Generates.literal (a:=fun _ => 0) (orderBit n) fn (.const S 0) l).pulled
    (orderBit n) fn (Map.rawWires fs n)

theorem Generates.bump (fs : FastNat S s) :
    Generates S (fun i => 78*s i) (fun i => Wired.bump (s i)) := by
  unfold Wired.bump
  apply ((Generates.add fs).left _).view
  have E := orderAssoc S (fun i => Fin (s i)) (fun i => Fin (s i)) (fun i => Fin (s i))
  exact E.go.thenMap (((Map.refl S _).sum (Map.flipSum S _ _)).thenMap E.back)

theorem Map.projectTY (s : S → ℕ) :
    Map S (fun i => Wired.projectTY (s i)) := by
  constructor
  intro T r l k hk
  apply hk.either
  · intro U q t j hj he
    simp only [he,Wired.projectTY]
    exact (hj.inr _).inr _
  · intro U q t j hj he
    simp only [he,Wired.projectTY]
    exact ((hj.inr _).inl _).inr _

theorem Generates.correlate (a : Generates S g y) (fs : FastNat S s) :
    Generates S (fun i => 8*g i+1417*s i+8)
      (fun i => Wired.correlate (y i)) := by
  have E := a.pulled (orderBoth fs) (fs.add fs) (Map.projectTY s)
  exact ((E.adj.seq ((Generates.bump fs).around E)).mean fs).mono (by intro i; omega)

end UnitaryQFT.Preprocessing.Wired.Printer
