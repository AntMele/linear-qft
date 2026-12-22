import HexagonV2.Mean.Uniform

/-!
# A single use of the circuit for every term

The two diagonal matrices refer to the same choice register. They may
reject an input or apply a phase. The zero block contains the average
of their products, multiplied entrywise by the intervening matrix.
-/

noncomputable section
namespace HexagonV2.Mean
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Simulation HexagonV2.Correction
open scoped ComplexConjugate
open UnitaryQFT.Preprocessing.Wired.Sampling


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


variable {U : Sq A} {P Q : A × B → ℂ}

def terms (U : Sq A) (P Q : A × B → ℂ) : Sq A :=
  of fun y x => U y x * avg (fun z => P (x,z) * Q (y,z))

omit [Reg A] in
theorem input_entry (U : Sq A) (P : A × B → ℂ) (x y : A) (z : B) :
    (onLeft U B * (diagonal P * onRight A (uniform B))) (y,z) (x,zeros B) =
      U y x * (P (x,z) * uniform B z (zeros B)) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [onLeft_apply,diagonal_mul,onRight_apply,ite_mul,mul_ite]

omit [Reg A] in
theorem terms_eq (U : Sq A) (P Q : A × B → ℂ) :
    zeroBlock (init A (zeros B))
      ((onRight A (uniform B))ᴴ *
        (diagonal Q * (onLeft U B * (diagonal P * onRight A (uniform B))))) =
          terms U P Q := by
  ext y x
  rw [Taylor.init_entry,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [diagonal_mul,input_entry,conjTranspose_apply,onRight_apply,apply_ite star,star_zero,
    ite_mul,zero_mul,← ite_sum_zero,Fintype.sum_ite_eq']
  rw [terms,of_apply,avg,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← uniform_weight z]
  change conj (uniform B z (zeros B)) * _ = _
  ring

theorem single_call (hu : Close U g d η)
    (hp : Builds (diagonal P) a b) (hq : Builds (diagonal Q) c t) :
    Close (terms U P Q) (g+a+c+73*width B) (d+b+t+72) η := by
  have hh := (uniform_build B).right A
  have he := ((((hh.close.seq hp.close).seq (left hu B)).seq hq.close).seq
    hh.adjoint.close).restrict
  rw [terms_eq,zero_add,zero_add,add_zero,add_zero] at he
  exact he.mono (by omega) (by omega) le_rfl

end HexagonV2.Mean
