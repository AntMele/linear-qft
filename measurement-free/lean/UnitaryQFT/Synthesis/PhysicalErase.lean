import UnitaryQFT.Synthesis.CircuitBounds

/-! A bound on the actual unitary, including all its work qubits.
The comparison is on the subspace on which the Fourier labels have
already been coherently copied. No postselection is needed. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Twirl Dyadic
open scoped Matrix.Norms.L2Operator

variable {p q k g : ℕ}

theorem joint {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {C : Type} [Fintype C] [DecidableEq C] {U : Sq C} {J : Op B C}
    {L T : Op A B} (hi : IsIso U) (hj : IsIso J) (hl : IsIso L) (ht : IsIso T)
    (he : ‖zeroBlock J U * L - T‖ ≤ 1/320) :
    ‖U * J * L - J * T‖ ≤ 1/12 := by
  apply le_of_sq_le_sq _ (by norm_num)
  apply (label_gram ((hi.mul hj).mul hl) (hj.mul ht)).trans
  have eq : (J*T)ᴴ * (U*J*L) - 1 = Tᴴ * (zeroBlock J U * L - T) := by
    rw [Matrix.mul_sub,ht.gram,conjTranspose_mul,zeroBlock]
    simp only [Matrix.mul_assoc]
  rw [norm_sub_rev,eq]
  have h := l2_opNorm_mul Tᴴ (zeroBlock J U * L - T)
  rw [l2_opNorm_conjTranspose] at h
  exact (mul_le_mul_of_nonneg_left (h.trans
    ((mul_le_of_le_one_left (norm_nonneg _) (iso_op_le ht)).trans he))
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

def PhysicalErase (q k g : ℕ) :=
  ∃ w ≤ g, ∃ U : Sq ((Words q k × Words q k) × Word w),
    Alphabet U (9*g) g ∧
    let J := init (Words q k × Words q k) (0 : Word w)
    ‖U * J * labeled q k -
      J * (init (Words q k) (zeros (Words q k)) * copies k (qft q))‖ ≤ 1/12

theorem physical (h : Erases q k g) : PhysicalErase q k g := by
  obtain ⟨_,⟨w,hw,U,hU,rfl⟩,he⟩ := h
  exact ⟨w,hw,U,Alphabet.of_gates hU,joint hU.iso (init_iso _) (labeled_iso _ _)
    ((init_iso _).mul (copies_iso k (qft_iso q))) he⟩

theorem physical_erasure (hp : threshold ≤ p) :
    PhysicalErase (wordWidth p) (pairIndex p+1)
      ((131000000+(10810000+40000*Nat.clog 2 (Nat.clog 2 (pairIndex p+1))))*2^p) :=
  physical (direct_erasure hp)

end UnitaryQFT.Readout
