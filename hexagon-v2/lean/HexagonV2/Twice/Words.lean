import HexagonV2.Twice.Signal

/-!
# Fourier eigenphases on a list of words

The sum in the exponent is an inner product modulo the word size.
The two inputs enter symmetrically.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


def wave (x y : ListWord I s) := χ (x ⬝ᵥ y)

omit [DecidableEq I] in
@[simp] theorem wave_norm (x y : ListWord I s) : ‖wave x y‖ = 1 := norm_χ _

omit [DecidableEq I] in
theorem wave_symm (x y : ListWord I s) : wave x y = wave y x := by
  rw [wave,wave,dotProduct_comm]

def shift (y : ListWord I s) : Sq (ListWord I s) :=
  perm (Equiv.addRight (-y))

theorem shift_iso (y : ListWord I s) : IsIso (shift y) := perm_iso _

theorem shift_eigen (y : ListWord I s) :
    shift y * transform I s = transform I s * diagonal (wave y) := by
  ext i x
  rw [shift,perm_mul,Matrix.mul_diagonal,transform_entry,transform_entry]
  rw [show (Equiv.addRight (-y)).symm i = i+y by simp,dotProduct_add,χ_add,wave_symm]
  exact (mul_assoc _ _ _).symm

def plusWords (I : Type) [Fintype I] (s : ℕ) :=
  LinearQFT.parallel (fun _ : I => UnitaryQFT.Shifts.wordHadamards s)

theorem plus_iso : IsIso (plusWords I s) :=
  LinearQFT.parallel_iso (fun _ => (UnitaryQFT.Shifts.wordHadamards_gates _).iso)

omit [DecidableEq I] in
theorem plus_entry (x : ListWord I s) :
    plusWords I s x 0 = ∏ _ : I, sc s := by
  apply prod_congr rfl
  intro i _
  have h := congrFun (UnitaryQFT.Shifts.wordHadamards_apply s) (x i)
  rw [mul_basis] at h
  exact h

theorem cancellation (x y : ListWord I s) :
    conj (transform I s x y) * plusWords I s x 0 * wave x y =
      (Fintype.card (ListWord I s) : ℂ)⁻¹ := by
  rw [transform_entry,plus_entry,wave_symm,wave,map_mul,map_prod]
  simp only [conj_sc]
  rw [show ∀ a b : ℂ, a * conj b * a * b = (a*a) * (conj b*b) by intros; ring,
    Complex.conj_mul',norm_χ]
  simp [ListWord,Word,ZMod.card,← mul_pow,sc_mul]

omit [DecidableEq I] in
theorem wave_sum (x y : ListWord I s) :
    transform I s x y = plusWords I s x 0 * wave x y := by
  rw [transform_entry,plus_entry,wave_symm]; rfl

theorem shifted_average (p : ListWord I s → ℝ) (x y : ListWord I s) :
    ∑ a : ListWord I s, (p (x+a) : ℂ) * conj (wave a y) * transform I s y (x+a) =
      (∑ u, (p u : ℂ)) * transform I s y x := by
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun u => (p u : ℂ)),sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [transform_entry,transform_entry,add_dotProduct,χ_add,wave]
  change _ = (p (x+a) : ℂ) * _
  have he : conj (χ (a ⬝ᵥ y)) * χ (a ⬝ᵥ y) = 1 := by rw [Complex.conj_mul',norm_χ]; simp
  linear_combination (p (x+a) : ℂ) * (∏ _ : I, sc s) * χ (x ⬝ᵥ y) * he

end HexagonV2.Twice
