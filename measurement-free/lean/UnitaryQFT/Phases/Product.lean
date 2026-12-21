import UnitaryQFT.Phases.Bound

/-!
# From local product phases to the signed average

Theorem `product_phase_bound` bounds the operator norm of the signed sum
of products of local amplitudes C(x,y) = χ(xy) f(x,y). The extra pairs
preserve the ideal phase in every summand, including the imperfect
compensations. We use I for the original pairs, J for the extra pairs
in the first shift, K for the coordinates of the encoded shift and Ω
for the random choices of the skew matrix.

The proof applies to fixed integer matrices satisfying the stated distance
and zero-row conditions. It does not construct the encoders or a circuit
realizing the weights of the signed sum. In particular 3/4 is the explicit
normalization of the matrix in `batch`.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT
open scoped Matrix.Norms.L2Operator

variable {I J K Ω : Type} {s t : ℕ} [Fintype I] [Fintype J] [Fintype K]

/-- The coefficient at zero is the mean over two independent words. -/
theorem coefficient_zero (f : Pair s → ℂ) :
    coefficient f 0 = (∑ x, ∑ y, f (x,y)) / ((2:ℂ)^s)^2 := by
  simp [coefficient, localMode, Fintype.sum_prod_type]

/-- The ideal diagonal entry is the product of the individual ideal phases. -/
theorem ideal_product (x : Input I s) :
    ideal x = ∏ i, χ (x.1 i * x.2 i) := by
  rw [ideal, dotProduct, χ_sum]

def localGate (f : Pair s → ℂ) (b : Pair s) : ℂ := χ (b.1 * b.2) * f b

def index (a : Args I J) : ℤ := a.X ⬝ᵥ a.Y + a.U ⬝ᵥ a.Z

theorem residual_gate (f : Pair s → ℂ) (a : Args I J) :
    residual (localGate f) a = χ ((index a : ℤ) : Word s) * residual f a := by
  simp only [residual, factors, localGate, prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp only [index, dotProduct, pairAt, Sum.elim_inl, Sum.elim_inr, Int.cast_add, χ_add,
    Int.cast_sum, Int.cast_mul, χ_sum]

theorem index_shifted (G H : Matrix J I ℤ) (M : Matrix J J ℤ) (x : Input I s) (r : J → ℤ) :
    χ ((index (shifted G H (M - Mᵀ) (reps x.1) (reps x.2) r) : ℤ) : Word s) = ideal x := by
  have he : index (shifted G H (M - Mᵀ) (reps x.1) (reps x.2) r) =
      reps x.1 ⬝ᵥ reps x.2 := phase_preserved _ _ _ _ _ _
  rw [he]
  simp only [ideal, dotProduct, reps, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val]

omit [Fintype I] in
theorem auxiliary_gate (f : Pair s → ℂ) (E : Matrix K J ℤ) (a : Args I J)
    (j : ℕ) (z : K → Word (j+1)) :
    fullAux (compensating (localGate f) E a j) z =
    χ ((((2:ℤ)^(s-(j+1)) • reps z) ⬝ᵥ (-(E *ᵥ a.U)) : ℤ) : Word s) *
      fullAux (compensating f E a j) z := by
  simp only [fullAux, compensating, localGate, prod_mul_distrib, dotProduct, scaled,
    reps, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast, χ_sum, Pi.neg_apply]

theorem gate_compensated (f : Pair s → ℂ) (E : Matrix K J ℤ) (a : Args I J)
    (j : ℕ) (z : K → Word (j+1)) :
    residual (localGate f) (encShift s E a z) * fullAux (compensating (localGate f) E a j) z =
      χ ((index a : ℤ) : Word s) *
        (residual f (encShift s E a z) * fullAux (compensating f E a j) z) := by
  have he : index (encShift s E a z) +
      ((2:ℤ)^(s-(j+1)) • reps z) ⬝ᵥ (-(E *ᵥ a.U)) = index a := by
    unfold index encShift
    dsimp only
    rw [add_assoc, ← mulVec_smul, compensate]
  rw [residual_gate, auxiliary_gate, mul_mul_mul_comm, ← χ_add, ← Int.cast_add, he]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq I] in
theorem encoded_gate (f : Pair s → ℂ) (E : Matrix K J ℤ) (a : Args I J)
    (t j : ℕ) (S : Finset J) :
    encoded s t j E S a (fullAux (compensating (localGate f) E a j)) (residual (localGate f)) =
      χ ((index a : ℤ) : Word s) *
        encoded s t j E S a (fullAux (compensating f E a j)) (residual f) := by
  let T := test (j+1) t (E *ᵥ plane j S)
  let F (f : Pair s → ℂ) (z : K → Word (j+1)) :=
    residual f (encShift s E a z) * fullAux (compensating f E a j) z
  have he : F (localGate f) = χ ((index a : ℤ) : Word s) • F f :=
    funext (gate_compensated f E a j)
  change T (F (localGate f)) = χ ((index a : ℤ) : Word s) * T (F f)
  rw [he, map_smul, smul_eq_mul]

omit [DecidableEq I] in
theorem implemented_gate (t : ℕ) (G H : Matrix J I ℤ) (M : Matrix J J ℤ)
    (E : Matrix K J ℤ) (rows : Finset J → Finset J) (f : Pair s → ℂ) (x : Input I s) :
    implemented t G H (M-Mᵀ) E rows (reps x.1) (reps x.2) (localGate f)
      (residual (localGate f)) = ideal x *
    implemented t G H (M-Mᵀ) E rows (reps x.1) (reps x.2) f (residual f) := by
  simp only [implemented, avg_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, residual_gate, encoded_gate, index_shifted, ← mul_sum, ← mul_sub,
    mul_div_assoc]

variable [Fintype Ω] [Nonempty Ω]

/-- Direct substitution of the actual local gate in all products. -/
def batch (t : ℕ) (G H : Matrix J I ℤ) (M : Ω → Matrix J J ℤ) (E : Matrix K J ℤ)
    (rows : Finset J → Finset J) (C : Pair s → ℂ) : Sq (Input I s) :=
  diagonal (fun x => (3/4:ℂ) * averaged t G H M E rows C x)

omit [Nonempty Ω] [DecidableEq I] in
theorem batch_eq (t : ℕ) (G H : Matrix J I ℤ) (M : Ω → Matrix J J ℤ) (E : Matrix K J ℤ)
    (rows : Finset J → Finset J) (f : Pair s → ℂ) :
    batch t G H M E rows (localGate f) = normalized t G H M E rows f := by
  unfold batch normalized
  congr 1
  funext x
  simp only [averaged, implemented_gate, ← mul_sum, mul_div_assoc]
  ring

/-- Operator norm for the full signed sum of actual local gate products.
The target D is diagonal with entries χ(x · y). -/
theorem product_phase_bound {G H : Matrix J I ℤ} (M : Ω → Matrix J J ℤ) {E : Matrix K J ℤ}
    (rows : Finset J → Finset J) (f : Pair s → ℂ)
    (hG : BinaryDistance (encoder G H) t) (hE : BinaryDistance E (2*t))
    (hrows : ∀ S, ∀ i ∈ rows S, ∀ k, G i k = 0 ∧ H i k = 0)
    (hzero : ∀ y, f (0, y) = 1) (hf : ∀ b, ‖f b‖ ≤ 1)
    {l B k : ℕ} (hB : 0 < B) (hδ : ∀ b, ‖f b - 1‖ ≤ 1 / (2:ℝ)^(16*B))
    (hs : s ≤ 2^l)
    (haux : l + Fintype.card J + 3*Fintype.card K + k + 1 ≤ 16*B*(t+1))
    (hmain : l + Fintype.card J + 1 + Fintype.card (I ⊕ J) + (t+1) + k + 1 ≤ 16*B*(t+1)) :
    ‖batch t G H M E rows (localGate f) -
      ((3/4:ℂ) * coefficient f 0 ^ Fintype.card (I ⊕ J)) •
         diagonal (ideal : Input I s → ℂ)‖ ≤ 1 / 2^k := by
  rw [batch_eq, ← diagonal_smul]
  exact batch_bound M rows f hG hE hrows hzero hf hB hδ hs haux hmain

end UnitaryQFT.Batch
