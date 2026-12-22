import UnitaryQFT.Words.Generate
import UnitaryQFT.Synthesis.WordCost

/-! To obtain half a batch of Fourier transforms, set the other inputs to zero. Their ideal outputs are uniform, so a layer of Hadamards clears them. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Banks

open Twirl Layer Outer Calibration Words WordLayers
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}


def index (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2*r) :=
  finSumFinEquiv.trans (finCongr (two_mul r).symm)

def together (r : ℕ) (A : Type) : (Fin r → A) × (Fin r → A) ≃ (Fin (2*r) → A) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((index r).arrowCongr (Equiv.refl A))

def wires (r : ℕ) (A : Type) [Reg A] :
    Pos (Fin (2*r) → A) ≃ Pos ((Fin r → A) × (Fin r → A)) :=
  (Equiv.prodCongr (index r).symm (Equiv.refl (Pos A))).trans (Equiv.sumProdDistrib _ _ _)

theorem read [Reg A] (x : (Fin r → A) × (Fin r → A)) (i : Pos (Fin (2*r) → A)) :
    atBit (together r A x) i = atBit x (wires r A i) := by
  rcases i with ⟨i,j⟩
  change atBit ((Equiv.sumArrowEquivProdArrow _ _ _).symm x ((index r).symm i)) j =
    atBit x (Equiv.sumProdDistrib _ _ _ ((index r).symm i,j))
  cases (index r).symm i <;> rfl

theorem entries [Fintype A] (X : Sq A) (x y : (Fin r → A) × (Fin r → A)) :
    copies (2*r) X (together r A x) (together r A y) =
      copies r X x.1 y.1 * copies r X x.2 y.2 := by
  change (∏ i, X (together r A x i) (together r A y i)) = _
  rw [←(index r).prod_comp,Fintype.prod_sum_type]
  simp [together,copies,parallel]
  rfl

abbrev line (r q : ℕ) := arrOrder (Equiv.refl (Fin r)) (wordOrder q)

def pad (c : Circuit (Rows (2*r) q)) : Circuit (Rows r q) :=
  hide (line r q) (seq (view c (wires r (Word q))) (right (adj (repeatAt r (mix q))) _))

theorem pad_size {c : Circuit (Rows (2*r) q)} (hc : Size c g) :
    Size (pad c) (g+8*(r*q)) :=
  (((hc.view _).seq ((Layer.repeat_size (mix_size q) r).adj.right _)).hide _).mono (by omega)

theorem blank (r q : ℕ) (z : Rows r q) :
    copies r (qft q) z (zeros _) = copies r (plusGate q) z (zeros _) := by
  simp [copies,parallel,zeros_array,mix_entry,qft_formula]

theorem reduced (r q : ℕ) :
    let R := Rows r q
    let l := together r (Word q)
    zeroBlock (init R (zeros R))
      (onRight R (copies r (plusGate q))ᴴ * (copies (2*r) (qft q)).submatrix l l) =
      copies r (qft q) := by
  intro R l
  ext x y
  have he := congrArg (fun M : Sq R => M (zeros R) (zeros R))
    (copies_iso r (plus_iso q)).gram
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply_eq] at he
  rw [read_block,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [onRight_apply,ite_mul,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Fintype.sum_ite_eq,submatrix_apply, l, entries,
    conjTranspose_apply]
  simp_rw [mul_left_comm _ (copies r (qft q) x y)]
  rw [←mul_sum]
  apply (congrArg (fun t => copies r (qft q) x y * t) (show _ = (1:ℂ) by
    refine Eq.trans (sum_congr rfl fun i _ => congrArg (fun t => star (copies r (plusGate q) i (zeros R)) * t) (blank r q i)) he)).trans
  exact mul_one _

theorem pad_ok {c : Circuit (Rows (2*r) q)} (hc : Close c (copies (2*r) (qft q)) d) :
    Close (pad c) (copies r (qft q)) d := by
  have ha := hc.view (together r _) (wires r _) read
  have hh := Layer.exact (((Layer.repeat_has (mix_has q) r).adj).right (Rows r q))
  have hs := (ha.seq hh (iso_op_le ((copies_iso _ (qft_iso _)).coords _ _))).hide (line r q)
  rw [reduced,add_zero] at hs
  exact hs

end Banks

end UnitaryQFT.Preprocessing.Wired
