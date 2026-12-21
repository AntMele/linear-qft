import Bridge.OutputInput
import Bridge.OutputCompress
import LinearQFT.Quantum.Ancilla

/-!
For a fixed reference dimension, we identify the adaptive circuit's data
channel with the original process written in binary coordinates.
-/

noncomputable section
namespace LinearQFT.Bridge
open Matrix QAlgorithms ConstOverheadCompile.Main AdaptiveCircuit
open scoped Kronecker Matrix

variable {m n a : ℕ}

def toBits (U : Sq (Word n)) : Sq (Qubits n) :=
  U.submatrix (bitsEquiv n).symm (bitsEquiv n).symm

def restrictOutput (j : Qubits a) (K : Op (Word n) (Qubits (n+a))) : Sq (Qubits n) :=
  Matrix.of fun x y => K (Fin.append x j) ((bitsEquiv n).symm y)

theorem restrict_input (j : Qubits a) (K : Sq (Qubits (n+a))) :
    restrictOutput j (K * input n a) = ancillaCompress K j := by
  ext x y
  simp [restrictOutput, Matrix.mul_apply, input, mul_ite, ancillaCompress]

theorem restrict_clean (j : Qubits a) (K : Sq (Word n)) :
    restrictOutput j (input n a * K) = if j = blank a then toBits K else 0 := by
  ext x y
  have he (z : Word n) :
      Fin.append x j = Fin.append (bitsEquiv n z) (blank a) ↔
      (bitsEquiv n).symm x = z ∧ j = blank a := by
    change join n a (x,j) = join n a (bitsEquiv n z,blank a) ↔ _
    rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq,Equiv.symm_apply_eq]
  by_cases hj : j = blank a
  · subst j
    simp [restrictOutput, input, Matrix.mul_apply, ite_mul, ← show blank a = (fun _ => false) from rfl,
      he, toBits]
  · simp only [restrictOutput, Matrix.of_apply, input, Matrix.mul_apply,
      ← show blank a = (fun _ => false) from rfl, he, hj, and_false, if_false, zero_mul,
      Finset.sum_const_zero, Matrix.zero_apply]

/-- Channel of a process on bit strings, with the reference first. -/
def native (F : Process (Word n) (Word n)) (m : ℕ) (X : Mtx m n) :=
  ∑ i, ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ toBits (F.K i)) * X *
       ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ toBits (F.K i))ᴴ

/-- Only the all-zero workspace contributes. Permuting paths does not
change their sum, including repeated or zero Kraus operators. -/
theorem native_eq {F : Process (Word n) (Word n)} {A : AdaptiveCircuit ArbGates (n+a)}
    (hA : (A.krausList.map (fun K => K * input n a)).Perm
      ((Finset.univ : Finset F.Outcome).toList.map (fun i => input n a * F.K i)))
    (X : Mtx m n) : A.dataChannelRef m X = native F m X := by
  let eval := fun (K : Sq (Qubits n)) =>
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * X * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ
  have he (j : Qubits a) :
      channelList (A.krausList.map fun K => ancillaCompress K j) X =
        ∑ i, eval (if j = blank a then toBits (F.K i) else 0) := by
    have h := ((hA.map (restrictOutput j)).map eval).sum_eq
    simp only [List.map_map,Function.comp_def,restrict_input,restrict_clean,
      Finset.sum_map_toList] at h
    simpa only [channelList,List.map_map,Function.comp_def] using h
  rw [data_list]
  simp only [he]
  rw [Finset.sum_eq_single (blank a)]
  · simp [native,eval]
  · intro j _ hj
    simp [hj,eval]
  · simp

end LinearQFT.Bridge
