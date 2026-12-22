import HexagonV2.Overlap.Fourier

/-!
# Matrix of the overlapping circuit

The circuit really composes the input permutation, the disjoint
transforms and the output permutation. The correction acts entrywise
and can therefore depend on both the input and the output digit.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

open Matrix
open scoped Kronecker

def target (M g : ℕ) [NeZero M] : Sq (Source M g) :=
  fourier (M^(g+1)) ⊗ₖ parallel g (fourier M)

def localLayer (M g : ℕ) [NeZero M] : Sq (Middle M g) :=
  parallel g (fourier (M^2)) ⊗ₖ fourier M

def circuit (M g : ℕ) [NeZero M] : Sq (Source M g) :=
  perm (output M g) * (localLayer M g * perm (input M g))

theorem fourier_iso (M : ℕ) [NeZero M] : IsIso (fourier M) := isIso_gram _ fourier_gram

theorem target_iso : IsIso (target M g) :=
  tensor_iso (fourier_iso _) (parallel_iso _ (fourier_iso _))

theorem circuit_iso : IsIso (circuit M g) :=
  (perm_iso _).mul ((tensor_iso (parallel_iso _ (fourier_iso _)) (fourier_iso _)).mul
    (perm_iso _))

theorem circuit_entry (a b : Source M g) :
    circuit M g b a = localLayer M g ((output M g).symm b) (input M g a) := by
  rw [circuit,perm_mul,Matrix.mul_apply]
  simp [perm]

theorem corrected_entry (a b : Source M g) :
    circuit M g b a * turn (residual a b) = target M g b a := by
  let s := input M g a
  let z := (output M g).symm b
  have ht : target M g b a = scale (M^(g+1)) * scale M^g * desiredPhase a b := by
    change fourier _ b.1 a.1 * (∏ i, fourier M (b.2 i) (a.2 i)) = _
    simp only [fourier,of_apply,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      desiredPhase]
    ring
  have hs : localLayer M g z s = scale (M^2)^g * scale M * shortPhase s z := by
    change (∏ i, fourier (M^2) (z.1 i) (s.1 i)) * fourier M z.2 s.2 = _
    simp only [fourier,of_apply,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      shortPhase]
    ring
  rw [ht,phase_identity,circuit_entry,hs,scale_pow,scale_pow,pow_two (scale M), mul_pow,pow_succ (scale M) g]
  unfold s z
  ring

/-- At binary word widths the first transform in the target is exactly
the QFT of all the original qubits. -/
theorem binary_target (q g : ℕ) :
    let e := (ZMod.ringEquivCongr (pow_mul 2 q (g+1))).toEquiv
    (target (2^q) g).submatrix (Equiv.prodCongr e (Equiv.refl _))
      (Equiv.prodCongr e (Equiv.refl _)) =
      qft (q*(g+1)) ⊗ₖ parallel g (qft q) := by
  have transfer {m n : ℕ} [NeZero m] [NeZero n] (h : m=n) :
      (fourier n).submatrix (ZMod.ringEquivCongr h) (ZMod.ringEquivCongr h) =
      fourier m := by subst n; cases m <;> rfl
  rw [target,← qubit_fourier,← qubit_fourier]
  ext ⟨i,u⟩ ⟨j,v⟩
  exact congrArg (· * parallel g (fourier (2^q)) u v)
    (congrArg (fun A => A i j) (transfer (pow_mul 2 q (g+1))))

end HexagonV2.Overlap
