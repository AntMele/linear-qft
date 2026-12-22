import UnitaryQFT.Retain.Sandwich

/-! Only the data and the two shifts are visible to the residual phase tests. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Retain

open Twirl Layer Outer Calibration Words Shifts
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}


def unpack (n : ℕ) : Word n × Shift n ≃ Space n Unit where
  toFun z := ((z.1,()),z.2)
  invFun z := (z.1.1,z.2)
  left_inv _ := rfl
  right_inv _ := rfl

def erase (n : ℕ) : Pos (Space n Unit) ≃ Pos (Word n × Shift n) where
  toFun
    | .inl (.inl j) => .inl j
    | .inl (.inr j) => nomatch j
    | .inr j => .inr j
  invFun
    | .inl j => .inl (.inl j)
    | .inr j => .inr j
  left_inv := by rintro ((j|j)|j) <;> first | rfl | exact nomatch j
  right_inv := by rintro (j|j) <;> rfl

theorem unpack_ok (Φ : Angle n) (U : Sq (Word n)) :
    (multiplex (Taylor.sandwich Φ (onLeft U Unit))).submatrix (unpack n) (unpack n) =
      multiplex (Taylor.localPart Φ U) := by
  ext ⟨y,j⟩ ⟨x,i⟩
  change (if j = i then Taylor.sandwich Φ (onLeft U Unit) i (y,()) (x,()) else 0) =
    (if j = i then Taylor.localPart Φ U i y x else 0)
  split
  · rw [Taylor.sandwich, Taylor.localPart, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply, submatrix_apply]
    change _ * onLeft U Unit (y-i.2,()) (x+i.1,()) * _ = _
    rw [onLeft_apply, if_pos rfl]
    rfl
  · rfl

variable {c : Circuit (Word n)} {X : Sq (Word n)} {v : Circuit (Shift n)} {Φ : Angle n}

def localCircuit (c : Circuit (Word n)) (v : Circuit (Shift n)) :=
  view (translated c v) (erase n)

theorem local_size (hc : Size c g) (hv : Size v j) :
    Size (localCircuit c v) (g+8*j+156*n+2) :=
  (translated_size hc hv).view _

theorem local_ok (hc : Close c X d) (hv : Close v (phasePair Φ) e) :
    Close (localCircuit c v) (multiplex (Taylor.localPart Φ X)) (d+2*e) := by
  rw [← unpack_ok]
  exact (translated_ok hc hv).view _ _ (by rintro x ((i|i)|i) <;> first | rfl | exact nomatch i)

end Retain

end UnitaryQFT.Preprocessing.Wired
