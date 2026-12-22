import UnitaryQFT.Retain.Local
import UnitaryQFT.Fourier.IdealCalibration

/-! A single passage through the corrected circuit suffices. Preparing the shifts and undoing their preparation extracts the uniform average. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Retain

open Twirl Layer Outer Calibration Words Shifts
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}


abbrev WithShifts (n : ℕ) := Word n × Shift n

def mean (c : Circuit (WithShifts n)) :=
  let mixAll := right (prepare n) (Word n)
  hide (B:=Shift n) (b:=n+n) finSumFinEquiv (seq mixAll (seq c (adj mixAll)))

variable {c : Circuit (WithShifts n)} {U : Shift n → Sq (Word n)}

theorem mean_size (hc : Size c g) : Size (mean c) (g+18*n) := by
  have hm := (prepare_size n).right (Word n)
  exact ((hm.seq (hc.seq hm.adj)).hide (b:=n+n) finSumFinEquiv).mono (by omega)

theorem mean_ok (hc : Close c (multiplex U) d) :
    Close (mean c) (∑ i, (↑(‖uniformShifts n i‖ ^ 2) : ℂ) • U i) d := by
  have hm := (prepare_has n).right (Word n)
  have he := ((Layer.exact hm).seq (Banks.finish_exact hc hm.adj) (contract hm)).hide
    (b:=n+n) finSumFinEquiv
  rw [zero_add,zeros_prod,zeros_word,←coherent] at he
  have h := coherent_sum (1 : Sq (Word n)) U
  simp only [zeroBlock,Matrix.mul_one,Matrix.one_mul,conjTranspose_one] at h
  rw [zeroBlock, h] at he
  exact he

theorem corrected_ok {Φ R : Angle n} {X : Sq (Word n)}
    (hc : Close c (multiplex (correctedTerm Φ R X)) d) :
    Close (mean c) ((7 / 8 : ℂ) • shiftAverage Φ R X) d := by
  rw [←corrected_sum]
  exact mean_ok hc

theorem scaled_ok (h : q/2+q/2 = q) {a : Circuit (WithShifts (q*(2*(k+1))))}
    (hc : Close a (multiplex (correctedTerm (near q (2*(k+1))) (UnitaryQFT.residual q (2*(k+1)))
      (comparisonBlock q k))) d) :
    Close (mean a) (wordScale q k • qft (q*(2*(k+1)))) d := by
  have he := corrected_ok hc
  rwa [averaged_comparisons _ _ h,smul_smul,←wordScale] at he

end Retain

end UnitaryQFT.Preprocessing.Wired
