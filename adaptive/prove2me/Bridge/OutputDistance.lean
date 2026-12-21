import Bridge.OutputIdentify
import LinearQFT.Quantum.Preservation
import LinearQFT.Quantum.TraceNorm

/-!
The source orders the registers as data, reference. The compiler orders them
as reference, data. We transport the distance bound by a permutation and
show that discarding the initialized workspace is contractive.
-/

noncomputable section
namespace LinearQFT.Bridge
open Matrix QAlgorithms ConstOverheadCompile.Main AdaptiveCircuit
open scoped Kronecker Matrix ComplexOrder

variable {m n a b : ℕ} {S : Set Gate} {δ : ℝ}

theorem init_density (a : ℕ) {X : Mtx m n} (h : WildeQIT.IsDensityOperator X) :
    WildeQIT.IsDensityOperator (initializeData a X) := by
  let R := row m n (blank a)
  have he : R * Rᴴ = 1 := by
    ext x y
    have inj : Function.Injective (fun x : Ref m n => (x.1, Fin.append x.2 (blank a))) := by
      intro u v huv
      have hh := congrArg Prod.snd huv
      change join n a (u.2,blank a) = join n a (v.2,blank a) at hh
      have hu := congrArg Prod.fst huv
      have hv := congrArg Prod.fst ((join n a).injective hh)
      exact Prod.ext hu hv
    rw [show R = row m n (blank a) from rfl, mul_row]
    change (if (x.1, Fin.append x.2 (blank a)) = (y.1, Fin.append y.2 (blank a)) then (1:ℂ) else 0) = _
    rw [Matrix.one_apply]
    by_cases hxy : x = y
    · simp [hxy]
    · rw [if_neg hxy, if_neg (mt (@inj x y) hxy)]
  change WildeQIT.IsDensityOperator (Rᴴ * X * R)
  refine ⟨h.1.conjTranspose_mul_mul_same R, ?_⟩
  rw [Matrix.trace_mul_cycle, he, Matrix.one_mul,h.2]

def traceOut (m n a : ℕ) : Process (Ref m (n+a)) (Ref m n) :=
  ⟨Qubits a, row m n⟩

theorem traceOut_tp (m n a : ℕ) : (traceOut m n a).TP := by
  let e : (Ref m n × Qubits a) ≃ Ref m (n+a) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (join n a))
  intro x
  have he := readRight_tp (A := Ref m n) (B := Qubits a) (fun i => x (e i))
  rw [len_reindex] at he
  change (∑ j : Qubits a, len (row m n j *ᵥ x)^2) = _
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  have hh : row m n j *ᵥ x = (readRight (Ref m n) (Qubits a)).K j *ᵥ (fun i => x (e i)) := by
    funext y
    rw [readRight_apply]
    change (row m n j *ᵥ x) y = x (y.1,Fin.append y.2 j)
    simp [Matrix.mulVec, dotProduct, row, ite_mul]
  exact congrArg (fun y => len y ^ 2) hh

theorem reduce_contract {X Y : Mtx m (n+a)} (h : TraceLE (X-Y) δ) :
    TraceLE (reduce n X - reduce n Y) δ := by
  change TraceLE ((traceOut m n a).act X - (traceOut m n a).act Y) δ
  rw [← Process.act_sub]
  exact (traceOut_tp m n a).contract h

def coords (n m : ℕ) : Word n × Fin m ≃ Ref m n :=
  (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (bitsEquiv n))

theorem permute_ref (m : ℕ) (U : Sq (Word n)) :
    perm (coords n m) * onLeft U (Fin m) * (perm (coords n m))ᴴ =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ toBits U := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [perm_conj]
  change onLeft U (Fin m) ((bitsEquiv n).symm x,i) ((bitsEquiv n).symm y,j) = _
  rw [onLeft_apply]
  simp [toBits, Matrix.one_apply]

theorem native_perm (F : Process (Word n) (Word n)) (X : Mtx m n) :
    let U := perm (coords n m)
    native F m X = U * (F.withRef (Fin m)).act (Uᴴ * X * U) * Uᴴ := by
  dsimp only
  unfold native Process.act
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← permute_ref]
  simp only [Process.withRef, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem native_distance {F G : Process (Word n) (Word n)} (h : F.DiamondLE G δ)
    {X : Mtx m n} (hx : WildeQIT.IsDensityOperator X) :
    TraceLE (native F m X - native G m X) δ := by
  let U := perm (coords n m)
  have hi : IsIso U := perm_iso _
  have hu : OpLE U 1 := hi.op
  have hX : TraceLE X 1 := (show Density X from ⟨hx.1,hx.2⟩).norm
  have hY : TraceLE (Uᴴ * X * U) 1 := by
    have hv := hu.adjoint zero_le_one
    simpa only [conjTranspose_conjTranspose,one_mul] using hX.sandwich hv hv zero_le_one zero_le_one
  rw [native_perm,native_perm]
  simp only [← Matrix.sub_mul, ← Matrix.mul_sub]
  simpa only [one_mul] using (h _ _ hY).sandwich hu hu zero_le_one zero_le_one

end LinearQFT.Bridge
