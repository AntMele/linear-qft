import LinearQFT.Resource.Weyl

/-!
Product vectors and product operators on a finite array. All registers have
named coordinates. No choice of a matrix flattening order is needed.
-/

noncomputable section
namespace LinearQFT
open Matrix Finset

variable {A B C I : Type}

def pairKet (x : Ket A) (y : Ket B) : Ket (A × B) := fun z => x z.1 * y z.2
def bundle [Fintype I] (v : I → Ket A) : Ket (I → A) := fun z => ∏ i, v i (z i)
def parallel [Fintype I] (U : I → Op A B) : Op (I → A) (I → B) :=
  of fun y x => ∏ i, U i (y i) (x i)

theorem pure_pair (x : Ket A) (y : Ket B) :
    pureState (pairKet x y) = Matrix.kronecker (pureState x) (pureState y) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pureState, vecMulVec_apply, kronecker, kroneckerMap_apply, pairKet, Pi.star_apply,
    Complex.star_def, map_mul]
  ring

theorem pair_smul (x : Ket A) (y : Ket B) (c d : ℂ) :
    pairKet (c • x) (d • y) = (c*d) • pairKet x y := by
  funext z
  simp only [pairKet, Pi.smul_apply, smul_eq_mul]
  ring

theorem pair_smul_left (x : Ket A) (y : Ket B) (c : ℂ) :
    pairKet (c • x) y = c • pairKet x y := by simpa using pair_smul x y c 1

theorem pair_smul_right (x : Ket A) (y : Ket B) (c : ℂ) :
    pairKet x (c • y) = c • pairKet x y := by simpa using pair_smul x y 1 c

theorem bundle_smul [Fintype I] (c : I → ℂ) (v : I → Ket A) :
    bundle (fun i => c i • v i) = (∏ i, c i) • bundle v := by
  funext z
  simp [bundle, prod_mul_distrib]

section
variable [Fintype A] [Fintype B]

theorem pair_len (x : Ket A) (y : Ket B) : len (pairKet x y) = len x * len y := by
  have he : len (pairKet x y)^2 = (len x * len y)^2 := by
    rw [len_sq, Fintype.sum_prod_type, mul_pow, len_sq, len_sq, sum_mul_sum]
    simp only [pairKet, norm_mul, mul_pow]
  exact (sq_eq_sq₀ (len_nonneg _) (mul_nonneg (len_nonneg _) (len_nonneg _))).mp he

omit [Fintype B] in
theorem append_product [DecidableEq A] (x : Ket A) (y : Ket B) :
    appendKet A y *ᵥ x = pairKet x y := by
  funext ⟨i,j⟩
  rw [append_vec]
  exact mul_comm _ _

theorem left_product [DecidableEq B] (U : Op A C) (x : Ket A) (y : Ket B) :
    onLeft U B *ᵥ pairKet x y = pairKet (U *ᵥ x) y := by
  funext ⟨i,j⟩
  rw [onLeft_mulVec]
  simp only [mulVec, dotProduct, pairKet, sum_mul, mul_assoc]

theorem right_product [DecidableEq A] (U : Op B C) (x : Ket A) (y : Ket B) :
    onRight A U *ᵥ pairKet x y = pairKet x (U *ᵥ y) := by
  funext ⟨i,j⟩
  rw [onRight_mulVec]
  simp only [mulVec, dotProduct, pairKet, mul_sum, mul_left_comm (x i)]

theorem read_product [DecidableEq A] [DecidableEq B] (x : Ket A) (y : Ket B) (s : B) :
    (readRight A B).K s *ᵥ pairKet x y = y s • x := by
  funext i
  rw [readRight_apply]
  exact mul_comm (x i) _

end

section
variable [Fintype I] [DecidableEq I] [Fintype A]

theorem bundle_len (v : I → Ket A) : len (bundle v) = ∏ i, len (v i) := by
  apply (sq_eq_sq₀ (len_nonneg _) (prod_nonneg fun _ _ => len_nonneg _)).mp
  simp only [len_sq, bundle, norm_prod, ← prod_pow, len_sq]
  exact (Fintype.prod_sum (fun i x => ‖v i x‖^2)).symm

theorem parallel_vec (U : I → Op A B) (v : I → Ket A) :
    parallel U *ᵥ bundle v = bundle (fun i => U i *ᵥ v i) := by
  funext z
  simp only [mulVec, dotProduct, parallel, of_apply, bundle, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => U i (z i) x * v i x)).symm

variable [Fintype B]

omit [Fintype A] in
theorem parallel_mul (U : I → Op B C) (V : I → Op A B) :
    parallel U * parallel V = parallel (fun i => U i * V i) := by
  ext y x
  simp only [Matrix.mul_apply, parallel, of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => U i (y i) z * V i z (x i))).symm

omit [DecidableEq I] [Fintype A] [Fintype B] in
theorem parallel_adjoint (U : I → Op A B) :
    (parallel U)ᴴ = parallel (fun i => (U i)ᴴ) := by
  ext i j
  simp [parallel, conjTranspose_apply]

omit [Fintype A] [DecidableEq I] in
theorem parallel_one [DecidableEq A] : parallel (fun _ : I => (1 : Sq A)) = 1 := by
  ext y x
  by_cases he : y = x
  · subst y
    simp [parallel]
  · have hh : ∃ i, y i ≠ x i := Function.ne_iff.mp he
    obtain ⟨i,hi⟩ := hh
    simp only [parallel, of_apply, Matrix.one_apply, if_neg he]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

omit [Fintype A] in
theorem parallel_gram [DecidableEq A] {U : I → Op A B} (h : ∀ i, (U i)ᴴ * U i = 1) :
    (parallel U)ᴴ * parallel U = 1 := by
  rw [parallel_adjoint, parallel_mul]
  simp only [h, parallel_one]

end
end LinearQFT
