import HexagonV2.Overlap.Tail

/-!
# Erasing the offset registers

The input offset is a product of windows. The corrected circuit sends it
to a product of Fourier windows. Erasing those vectors after restricting
the frequencies gives one factor of the retained probability per word.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

open Matrix
open scoped Kronecker

variable {W : ℕ}

def attach (g : ℕ) {M : ℕ} [NeZero M] (v : Op Unit (ZMod M)) :
    Op (ZMod (M^(g+1))) (Source M g) :=
  of fun b x => if b.1 = x then ∏ i, v (b.2 i) () else 0

def valid (W : ℕ) (k : Words M g) := ∀ i, |signed (k i)| < (W:ℤ)

instance (W : ℕ) (k : Words M g) : Decidable (valid W k) := by
  unfold valid; infer_instance

def filterOut (M g W : ℕ) [NeZero M] : Sq (Source M g) :=
  diagonal (fun y => if valid W y.2 then 1 else 0)

theorem propagate (M g W : ℕ) [NeZero M] :
    target M g * attach g (window M W) =
    attach g (transformed M W) * fourier (M^(g+1)) := by
  ext ⟨y,k⟩ x
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [target,kronecker_apply,attach,of_apply,mul_ite,mul_zero,
    ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq',sum_ite_eq,mem_univ,if_true]
  simp only [parallel,transformed,of_apply,Matrix.mul_apply]
  simp_rw [mul_assoc,← prod_mul_distrib]
  rw [← mul_sum,← Fintype.prod_sum (fun (i : Fin g) (j : ZMod M) =>
    fourier M (k i) j * window M W j ()),mul_comm]

theorem tensor_weight (p : ZMod M → Prop) [DecidablePred p] (v : Op Unit (ZMod M)) :
    (∑ k : Words M g, if (∀ i, p (k i)) then
      conj (∏ i, v (k i) ()) * (∏ i, v (k i) ()) else 0) =
    ((∑ t, if p t then ‖v t ()‖^2 else 0 : ℝ):ℂ)^g := by
  let f (t : ZMod M) : ℂ := if p t then conj (v t ()) * v t () else 0
  have he (k : Words M g) :
      (if (∀ i, p (k i)) then conj (∏ i, v (k i) ()) * (∏ i, v (k i) ()) else 0) =
        ∏ i, f (k i) := by
    simp only [f,Fintype.prod_ite_zero,map_prod,prod_mul_distrib]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (_ : Fin g) (k : ZMod M) => f k)]
  simp [f,Complex.conj_mul',prod_const,apply_ite Complex.ofReal]

theorem gram_weight (p : ZMod M → Prop) [DecidablePred p] (v : Op Unit (ZMod M)) :
    (attach g v)ᴴ * (diagonal (fun y : Source M g =>
      if ∀ i, p (y.2 i) then (1:ℂ) else 0) * attach g v) =
    ((∑ t, if p t then ‖v t ()‖^2 else 0 : ℝ):ℂ)^g • (1 : Sq (ZMod (M^(g+1)))) := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,Matrix.one_apply]
  simp only [conjTranspose_apply,Complex.star_def,diagonal_mul,attach,of_apply,
    apply_ite (starRingEnd ℂ),map_zero,ite_mul,zero_mul,mul_ite,mul_zero,one_mul,
    ← ite_sum_zero,sum_ite_eq',mem_univ,if_true,smul_eq_mul]
  by_cases h : x = y
  · subst y
    simpa using tensor_weight (g:=g) p v
  · simp [h,Ne.symm h]

theorem retained_gram (M g W : ℕ) [NeZero M] :
    (attach g (transformed M W))ᴴ * (filterOut M g W * attach g (transformed M W)) =
    (retained M W : ℂ)^g • (1 : Sq (ZMod (M^(g+1)))) :=
  gram_weight (fun k : ZMod M => |signed k| < (W:ℤ)) (transformed M W)

def erase (W : ℕ) (U : Sq (Source M g)) : Sq (ZMod (M^(g+1))) :=
  (attach g (transformed M W))ᴴ * (filterOut M g W * (U * attach g (window M W)))

theorem erase_target (M g W : ℕ) [NeZero M] :
    erase W (target M g) = (retained M W : ℂ)^g • fourier (M^(g+1)) := by
  rw [erase,propagate,← Matrix.mul_assoc (filterOut _ _ _),← Matrix.mul_assoc,retained_gram,
    Matrix.smul_mul,Matrix.one_mul]

end HexagonV2.Overlap
