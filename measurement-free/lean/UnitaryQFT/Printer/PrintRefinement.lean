import UnitaryQFT.Printer.RawSeed

/-! The number of refinements is fixed before the input width is chosen. Every refinement can therefore be included in the same finite program. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}

variable {y : ∀ i, Circuit (Shift (s i))} {l : ∀ i, Calibration.Lists (s i)}

theorem Generates.refineOnce (a : Generates S g y) (fs : FastNat S s)
    (h : ∀ i, Size (y i) (g i)) :
    Generates S (fun i => 1300000*(g i+s i+1)) (fun i => Wired.refineOnce (y i)) := by
  apply ((a.correlate fs).boost (orderBoth fs) (fs.add fs)
    (fun i => (correlate_size (h i)).space)).mono
  intro i
  omega

theorem Generates.repeated (a : Generates S (fun i => C*s i) y)
    (fs : FastNat S s) (hs : ∀ i, 1 ≤ s i) (h : ∀ i, Size (y i) (C*s i)) (j : ℕ) :
    Generates S (fun i => Wired.budget C j*s i)
      (fun i => repeatStep (y i) j) := by
  induction j with
  | zero => exact a
  | succ j ih =>
    simp only [repeatStep]
    apply (ih.refineOnce fs (fun i => repeat_size (h i) (hs i) j)).mono
    intro i
    rw [Wired.budget,mul_assoc,add_mul]
    have := hs i
    omega

theorem Generates.axes (a : Generates S g y) (fs : FastNat S s) :
    Generates S (fun i => 21000000*(g i+s i+1)) (fun i => Wired.axes (y i)) := by
  have E := Generates.nzSign fs
  have X := (E.right (fun i => Word (s i))).whenSet a (orderBoth fs) (fs.add fs)
  exact ((E.left (fun i => Word (s i))).whenSet X (orderBoth fs) (fs.add fs)).mono
    (by intro i; omega)

theorem SeedAccess.localList (q : SeedAccess S l)
    (fs : FastNat S s) (hs : ∀ i, 1 ≤ s i) (h : ∀ i, (l i).Valid C) (j : ℕ) :
    Generates S (fun i => localFactor C j*(s i+1))
      (fun i => Wired.localList (s i) j (l i).product) := by
  have L (i : S) : (l i).product.length+49*(l i).width ≤ 50*C*s i := by
    have := (h i).prod_length
    have := (h i).right
    rw [mul_assoc]
    omega
  have A := (Generates.raw fs q.width q.product).mono L
  have B := A.repeated fs hs (fun i => (raw_size _ _).mono (L i)) j
  apply (B.axes fs).mono
  intro i
  unfold localFactor
  rw [mul_assoc]
  ring_nf
  omega

theorem HasPorts.localProducts (q : HasPorts S R) (e : Indexing S (fun i => Index.fin (n i)))
    (hn : ∀ i, 0 < n i) (r : SeedAccess S l)
    (fs : FastNat S s) (hs : ∀ i, 1 ≤ s i) (h : ∀ i, (l i).Valid C) (j : ℕ) :
    Generates S (fun i => Arguments.phaseFactor R (localFactor C j)*n i*(s i+1))
      (fun i => Arguments.products R (Index.fin (n i)) (hn i) (s i)
        (Wired.localList (s i) j (l i).product)) :=
  q.products e hn fs (.const S _) (r.localList fs hs h j)

end UnitaryQFT.Preprocessing.Wired.Printer
