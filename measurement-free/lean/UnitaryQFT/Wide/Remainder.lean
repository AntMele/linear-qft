import UnitaryQFT.Wide.Slice

/-! A piece pair whose denominator is too wide for a single subword supplies one of the small phases in Appendix L. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Wide

open BitPlans Inner Calibration
variable {w a h m n i j r k p g C D s t b : ℕ}


noncomputable def minor (h i j : ℕ) (z : Pairs m w) : Events.Boxes m h h :=
  fun l => (part h (z.1 l).val i,part h (z.2 l).val j)

def minorPins (m w h i j : ℕ) : Read (Pairs m w) (Events.Boxes m h h) := fun x =>
  Sum.elim (fun l => Sum.map id (fun u => Sum.inl (x.1,u)) (pins w h h i 0 l))
    (fun l => Sum.map id (fun u => Sum.inr (x.1,u)) (pins w h h j 0 l)) x.2

theorem minor_read (m w h i j : ℕ) :
    Reads (minorPins m w h i j) (minor h i j) := by
  rintro z ⟨l,r|r⟩
  · change atBit (part h (z.1 l).val i) r = _
    rw [reads_part w h i (z.1 l) r]
    simp only [minorPins,Sum.elim_inl]
    cases pins w h h i 0 r <;> rfl
  · change atBit (part h (z.2 l).val j) r = _
    rw [reads_part w h j (z.2 l) r]
    simp only [minorPins,Sum.elim_inr]
    cases pins w h h j 0 r <;> rfl

def excess (w h i j : ℕ) := places w h i j - (h+h)

theorem minor_eq (ha : h+h < places w h i j) (z : Pairs m w) :
    Routing.target (excess w h i j) (minor h i j z) = portion h i j z := by
  unfold Routing.target
  rw [show h+h+excess w h i j = places w h i j by unfold excess;omega]
  rfl

theorem gap (hw : h ∣ w) (ha : h+h < places w h i j) :
    h ≤ excess w h i j ∧ excess w h i j ≤ w := by
  have hh : h ∣ places w h i j :=
    Nat.dvd_sub hw (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hv : h ∣ excess w h i j := Nat.dvd_sub hh (dvd_add (dvd_refl _) (dvd_refl _))
  exact ⟨Nat.le_of_dvd (by unfold excess;omega) hv,
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)⟩

end Wide

end UnitaryQFT.Preprocessing.Wired
