import Bridge.OutputDistance

/-!
The target is the positive-sign Fourier transform in binary coordinates.
Reference dimensions and unhalved trace distances are those of Prove2Me.
-/

noncomputable section
namespace LinearQFT.Bridge
open Matrix QAlgorithms ConstOverheadCompile.Main AdaptiveCircuit
open scoped Kronecker Matrix

def qftTarget (n m : ℕ) (X : Mtx m n) : Mtx m n :=
  let U := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ toBits (qft n)
  U * X * Uᴴ

theorem qft_native (n m : ℕ) (X : Mtx m n) :
    native (fourierChannel n) m X = qftTarget n m X := by
  change (∑ _ : Unit, qftTarget n m X) = _
  simp

/-- Initializing and discarding the original workspace preserves the
compiler's error bound on the data, including an arbitrary reference. -/
theorem output {n a b : ℕ} {F : Process (Word n) (Word n)}
    {A : AdaptiveCircuit ArbGates (n+a)} {B : AdaptiveCircuit CliffordT (n+a+b)}
    {δ : ℝ} (hA : (A.krausList.map (fun K => K * input n a)).Perm
      ((Finset.univ : Finset F.Outcome).toList.map (fun i => input n a * F.K i)))
    (hc : DiamondClose B.dataChannelRef A.channelRef δ) :
    ∃ C : AdaptiveCircuit CliffordT (n+(a+b)),
      C.maxGates ≤ B.maxGates ∧ DiamondClose C.dataChannelRef (native F) δ := by
  refine ⟨regroup (Nat.add_assoc n a b) B, (regroup_count _ _).le, ?_⟩
  intro m X hX
  rw [← native_eq hA, regroup_data, data_eq A X]
  apply (NormCheck.standard _ _).mp
  apply reduce_contract
  exact (NormCheck.standard _ _).mpr (hc m _ (init_density a hX))

end LinearQFT.Bridge
