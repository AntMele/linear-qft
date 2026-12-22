import UnitaryQFT.TCount.Test
import UnitaryQFT.TCount.Fourier
import UnitaryQFT.Precision.Fourier

/-! One basis input out of every sixteen has the required output phase. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

open Precision (D D_pos t D_eval coeff_even)

variable {n : ℕ}

def site (i : Fin n) (j : Axis) : Fin n → Axis :=
  fun l => if l=i then j else idA

theorem prod_word_op (j k : Fin n → Axis) (x y : Word n) :
    ((words n).op j * (words n).op k) x y =
      ∏ l, (sigma (j l) * sigma (k l)) (bit x l) (bit y l) := by
  simp only [Matrix.mul_apply,word_apply,← prod_mul_distrib]
  rw [Fintype.prod_sum (fun (l : Fin n) (a : Bool) => sigma (j l) (bit x l) a *
    sigma (k l) a (bit y l)), ← Equiv.sum_comp (bitsEquiv n)]
  rfl

theorem xy (i : Fin n) : (words n).Anti (site i xA) (site i yA) := by
  constructor
  have hc : sigma xA * sigma yA = -(sigma yA * sigma xA) := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply,sigma]
  ext x y
  rw [Matrix.neg_apply,prod_word_op,prod_word_op,
    ← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun l =>
      (sigma (site i yA l) * sigma (site i xA l)) (bit x l) (bit y l)) (mem_univ i)]
  have he : (∏ l ∈ univ.erase i, (sigma (site i xA l) * sigma (site i yA l))
      (bit x l) (bit y l)) =
      ∏ l ∈ univ.erase i, (sigma (site i yA l) * sigma (site i xA l)) (bit x l) (bit y l) := by
    apply prod_congr rfl; intro l hl
    simp [site,(mem_erase.mp hl).1]
  rw [he]; simp [site,hc]

theorem single_site (x : Word n) (i : Fin n) (j : Axis) :
    (words n).r (column x) (site i j) = valAt (χ (x * 2^i.val)) j := by
  rw [col_r,prod_eq_single i]
  · simp [site]
  · intro l _ hl; simp [site,hl,valAt]
  · simp

theorem good_phase (x : Word n) :
    χ (joinWord x (1:Word 4) * 2^n) = χ (1:Word 4) := by
  have ha := χ_scaled (show 4 ≤ n+4 by omega) (joinWord x (1:Word 4)).val
  rw [scaled,Nat.add_sub_cancel,ZMod.natCast_zmod_val,mul_comm] at ha
  have he : ((joinWord x (1:Word 4)).val : Word 4) = 1 := by
    apply ZMod.val_injective _
    rw [ZMod.val_natCast,join_low]
  rw [ha,he]

theorem selected_test (x : Word n) :
    let i : Fin (n+4) := ⟨n,by omega⟩
    (words _).reading (site i xA) (site i yA) (t-1)
      (column (joinWord x (1:Word 4))) = Real.sqrt D := by
  dsimp only [Frame.reading]
  rw [single_site,single_site,good_phase,← coeff_even]
  simp [valAt,Precision.coeff,Precision.weight,Precision.root,Precision.rt,
    Complex.div_ofReal_re,Complex.div_ofReal_im]
  have hs := Real.sqrt_pos.mpr D_pos
  field_simp
  nlinarith [D_eval,Real.sq_sqrt D_pos.le]

theorem selected_precision (x : Word n) {k : ℕ} {v : Ket (Word (n+4))}
    (h : (words _).Prepared k v) :
    len v^2 / (32 * 2^(6*k)) ≤ len v^2 - hits (column (joinWord x (1:Word 4))) v :=
  (xy ⟨n,by omega⟩).precision h (col_norm _) (selected_test x)
