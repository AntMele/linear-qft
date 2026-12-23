import HexagonV2.Checks.Seeds
import HexagonV2.Physical.Printed
import UnitaryQFT.SeedMaker.Generate
import UnitaryQFT.Layer.Transform
import UnitaryQFT.Layer.ScalarError
import UnitaryQFT.Calibration.Program

/-!
# A product phase for one Fourier word

The seed guarantees accuracy on diagonal entries. The raw circuit
copies its arguments before invoking the seed, which makes the zero
block diagonal. Padding shifts just the first operand so that the
ideal phase is unchanged.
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

/-- Relabeling the wires of a batch of size one. -/
def oneOrder (A : Type) [Reg A] : Pos (Fin 1 → A) ≃ Pos A where
  toFun i := i.2
  invFun j := (0,j)
  left_inv := by rintro ⟨i,j⟩; rw [Subsingleton.elim i 0]
  right_inv _ := rfl

def oneRow (A : Type) : A ≃ (Fin 1 → A) where
  toFun x := fun _ => x
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by funext i; rw [Subsingleton.elim i 0]

def pairOrder (s : ℕ) : Pos (Shift s) ≃ Pos (Batch.Input (Fin 1) s) :=
  Equiv.sumCongr (oneOrder (Word s)).symm (oneOrder (Word s)).symm

def padded (s t : ℕ) (X : ProductList) : Circuit (Shift s) :=
  pullList (bothOrder t) (Inner.extendRead s t) (Wired.raw t X.gates)

def product (s t : ℕ) (X : ProductList) : Circuit (Batch.Input (Fin 1) s) :=
  Wired.view (padded s t X) (pairOrder s)

theorem product_bounded {X : ProductList} (hw : X.width ≤ C*t)
    (hg : X.gates.length ≤ C*t) (s : ℕ) :
    Size (product s t X) ((50*C+98)*t) := by
  have hh := (pullList_size (raw_size t X.gates) (bothOrder t)
    (Inner.extendRead s t)).view (pairOrder s)
  apply hh.mono
  rw [add_mul,mul_assoc]
  omega

theorem product_size {X : ProductList} (h : X.Fits t C) (s : ℕ) :
    Size (product s t X) ((50*C+98)*t) :=
  product_bounded h.2.1 h.2.2.1 s

theorem padded_close {X : ProductList} (h : X.Fits t C) (hs : s ≤ t) :
    Layer.Close (padded s t X) (diagonal (fun z : Shift s => χ (z.1*z.2))) (1/(2:ℝ)^t) := by
  have hh := Wired.raw_has t X.gates
  rw [Seed.raw_correct] at hh
  have hv : Inner.Approx (Wired.raw t X.gates) (fun z : Shift t => χ (z.1*z.2)) (1/(2:ℝ)^t) :=
    ⟨_,hh,fun z => h.2.2.2 z.1 z.2⟩
  apply Layer.of_diagonal
  simpa only [Function.comp_def,Inner.extended hs] using
    hv.project (bothOrder t) (Inner.extend_read s t)

theorem product_close {X : ProductList} (h : X.Fits t C) (hs : s ≤ t) :
    Layer.Close (product s t X) (productLayer s 1) (1/(2:ℝ)^t) := by
  let e := (oneRow (Word s)).symm.prodCongr (oneRow (Word s)).symm
  have hv := (padded_close h hs).view e (pairOrder s) (by rintro x (i|i) <;> rfl)
  convert hv using 1
  ext x y
  simp only [productLayer,submatrix_apply,diagonal_apply,e.injective.eq_iff]
  rw [Batch.ideal_product,Fintype.prod_unique]
  rfl

end HexagonV2.WordSeeds
