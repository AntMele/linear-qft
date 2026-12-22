import UnitaryQFT.Banks.Order

/-! The output permutation is exact. The only approximation error comes from six half batches of Fourier transforms and two product layers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Banks

open Twirl Layer Outer Calibration Words WordLayers
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}

open Shifts


variable {c : Circuit (W q k)} {v : Products q k e j}


theorem finish_exact [Reg A] [Fintype A] [DecidableEq A] {X V : Sq A}
    {a b : Circuit A} (ha : Close a X d) (hb : Has b V) : Close (seq a b) (V*X) d := by
  obtain ⟨U,hu,h⟩ := ha
  refine ⟨_,hu.seq hb,?_⟩
  rw [←Matrix.mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (contract hb)).trans h)

def connect (c : Circuit (W q k)) (v : Products q k e j) : Circuit (Register q k) :=
  seq (view (both c v) (slots q k true)) (permute q k)

theorem connect_ok (he : q/2+q/2 = q) (hc : Close c (transforms q k) d) (v : Products q k e j) :
    Close (connect c v) (comparisonBlock q k) (6*d+2*e) := by
  have hh := (both_ok he hc v).view (pack q k true) (slots q k true) (bit_at true)
  have ht := finish_exact hh (permute_ok q k)
  convert ht using 1
  ext i l
  rw [← comparison_block q k he,Matrix.submatrix_apply,perm_mul,Matrix.submatrix_apply,read_block]
  simp [comparisonUnitary,ordering]

theorem connect_size (hc : Size c g) (v : Products q k e j) :
    Size (connect c v) (18*g+2*j+430*(q*(2*(k+1)))) :=
  (((both_size hc v).view _).seq (shuffle_size (wordOrder _) _ _)).mono (by omega)

end Banks

end UnitaryQFT.Preprocessing.Wired
