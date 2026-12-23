import HexagonV2.WordSeeds.Phase

/-!
# One amplified word

The existing calibrated Fourier circuit is used with one row.
Its integer program evaluates the overlap of the actual low-precision
reader and chooses three dyadic cutoffs. The two product calls and
the error of the scalar give a common zero-block estimate.
-/

namespace HexagonV2.WordSeeds
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Twirl
open Bootstrap Calibration
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {w a b c C D F g i j k l m n p q r s t u : ℕ}

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 1000000

def calibration (v : Listing.Source s) (t : ℕ) :=
  Calibration.Fourier.runPlan (s:=s) (w:=v.workBits) (a:=0) v.gates t

def wordCircuit (X : ProductList) (v : Listing.Source s) (t : ℕ) :=
  Wired.view (Layer.transform (s:=s) (w:=v.workBits) (a:=0) v.gates
    (product s t X) (calibration v t).out.cuts t) (oneOrder (Word s))

def costFactor (C D : ℕ) := 4000*C+1000*D+40000000

variable {X : ProductList} {v : Listing.Source s}

theorem wordCircuit_bounded (hwX : X.width ≤ C*t) (hgX : X.gates.length ≤ C*t)
    (hvw : s+v.workBits ≤ D*s) (hvg : v.gates.length ≤ D*s) (hs : s ≤ t) (ht : 0 < t) :
    Size (wordCircuit X v t) (costFactor C D*t) := by
  have hh := Layer.transform_size (s:=s) (w:=v.workBits) (a:=0) v.gates
    (product_bounded hwX hgX s) (calibration v t).out.cuts t
  apply (hh.view (oneOrder (Word s))).mono
  have hw := hvw.trans (Nat.mul_le_mul_left D hs)
  have hg := hvg.trans (Nat.mul_le_mul_left D hs)
  unfold Layer.expense costFactor
  ring_nf at hw hg ⊢
  omega

theorem wordCircuit_size (hX : X.Fits t C) (hv : Bootstrap.Fits D v)
    (hs : s ≤ t) (ht : 0 < t) :
    Size (wordCircuit X v t) (costFactor C D*t) :=
  wordCircuit_bounded hX.2.1 hX.2.2.1 hv.1 hv.2.1 hs ht

theorem scalar_error (hv : Bootstrap.Fits D v) (hs : 3 ≤ s) (he : 2 ∣ s) (ht : 4 ≤ t) :
    let b := overlap (Calibration.Fourier.core (s:=s) (w:=v.workBits) (a:=0) v.gates)
    let u := (calibration v t).out.cuts
    u.Valid t ∧ ‖gamma (u.val t * b) - 1‖ ≤ 70/(2:ℝ)^t := by
  have h₀ := Calibration.Fourier.plan_eq (s:=s) (w:=v.workBits) (a:=0) v.gates hs he ht hv.2.2
  obtain ⟨hu,hz⟩ := Calibration.Fourier.choose_correct (s:=s) (w:=v.workBits) (a:=0) v.gates hs he ht hv.2.2
  rw [Calibration.Fourier.output_eval (s:=s) (w:=v.workBits) (a:=0) v.gates hs he hu,norm_sub_rev] at hz
  simp only [calibration,h₀]
  exact ⟨hu,hz⟩

theorem wordCircuit_close (hX : X.Fits t C) (hv : Bootstrap.Fits D v)
    (hs : 3 ≤ s) (he : 2 ∣ s) (ht : 4 ≤ t) (hw : s ≤ t) :
    Layer.Close (wordCircuit X v t) (qft s) (76/(2:ℝ)^t) := by
  obtain ⟨hu,hz⟩ := scalar_error hv hs he ht
  have hh := Layer.transform_close (s:=s) (w:=v.workBits) (a:=0) v.gates
    (product_close hX hw) hu
  rw [pow_one] at hh
  have ha := hh.change (copies_iso 1 (qft_iso s)) hz
  rw [one_smul] at ha
  have hb := ha.view (oneRow (Word s)) (oneOrder (Word s)) (by rintro x ⟨i,j⟩; rfl)
  convert hb using 1
  · ext x y
    simp only [submatrix_apply,copies,parallel,of_apply,Fintype.prod_unique]
    rfl
  · ring

end HexagonV2.WordSeeds
