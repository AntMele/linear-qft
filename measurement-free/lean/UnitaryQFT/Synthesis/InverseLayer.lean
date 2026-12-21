import UnitaryQFT.Synthesis.TruncatedCost
import UnitaryQFT.Synthesis.EstimateCost

/-! Each word receives its own gradient register. Its precision equals
the word width, so even after summing the errors over every word in
the code the total error is small. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Subword Scalar Twirl Dyadic
open scoped Matrix.Norms.L2Operator

variable {p q w : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def price (q w : ℕ) :=
  2 * (w * gates q + w) + q * charge w + clean q + w + work q

theorem forward_approx (q : ℕ) (hw : 0 < w) :
    ApproxBlock (forward w q) (price q w) (2 * (w * (1/(2:ℝ)^q))) := by
  obtain ⟨W,hW,he⟩ := forward_cost w q
  obtain ⟨V,hV,hv⟩ := reuse_gradient (forward_iso q hw) hW he q
  let J := init (Bits q) ((0 : Word w), (0 : Word (work q)))
  have hj : IsIso J := init_iso _
  have hc : Compiles (zeroBlock J V) (price q w) := by
    apply Compiles.of_aux hV (by simp only [width_prod,width_word,price]; omega) (by unfold price; omega)
      (by unfold price; omega)
    simp [J,read_block]
  refine ⟨_,hc,?_⟩
  have eq : zeroBlock J V - forward w q = Jᴴ * (V*J-J*forward w q) := by
    rw [zeroBlock,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hj.gram,one_mul]
  rw [eq]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) (iso_op_le hj)).trans
    ((operator_error_iff _ _ (by positivity)).mp hv)

/-- This constant is an upper bound and is not optimized. -/
theorem inverse_cost (hq : 1 ≤ q) :
    ApproxBlock (truncated q 28)ᴴ (32000000*q) (56*(1/(2:ℝ)^q)) := by
  have h := (forward_approx q (by decide : 0 < 28)).wire (reverse_wire q) (word_wire q)
  rw [← truncated_eq q (by decide : 0 < 28)] at h
  exact h.adjoint.mono
    (by rw [width_word]; unfold price gates charge clean work; omega) (by norm_num; linarith)

theorem inverse_iso (q : ℕ) : IsIso (truncated q 28)ᴴ := isIso_gram _ (by
  rw [Matrix.conjTranspose_conjTranspose]
  exact Matrix.mul_eq_one_comm.mp (truncated_gram q (by decide : 0 < 28)))

theorem inverse_layer (hq : p+18 ≤ q) (hn : Fintype.card I ≤ 2^p) :
    ApproxBlock (parallel (fun _ : I => (truncated q 28)ᴴ))
      (Fintype.card I * (32000000*q)) (1/2560) := by
  have h := (inverse_cost (by omega : 1 ≤ q)).copies (inverse_iso q) (Fintype.card I)
  let e := (Fintype.equivFin I).symm
  let r := Equiv.arrowCongr e.symm (Equiv.refl (Word q))
  have hr : Wiring r := by
    rintro ⟨i,j⟩
    exact ⟨(e i,j),fun _ => rfl⟩
  have he : parallel (fun _ : I => (truncated q 28)ᴴ) =
      (copies (Fintype.card I) (truncated q 28)ᴴ).submatrix r r := by
    ext x y
    exact (Equiv.prod_comp e (fun i => (truncated q 28)ᴴ (x i) (y i))).symm
  rw [he]
  apply (h.view hr).mono le_rfl
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have han : Fintype.card I * (56*1) * 2560 ≤ 2^q := by
    calc
      _ ≤ 2^p * 2^18 := by rw [mul_assoc]; exact Nat.mul_le_mul hn (by decide)
      _ = 2^(p+18) := (pow_add _ _ _).symm
      _ ≤ 2^q := Nat.pow_le_pow_right (by decide) hq
  exact_mod_cast han

end UnitaryQFT.Readout
