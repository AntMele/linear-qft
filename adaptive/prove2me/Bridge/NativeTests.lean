import Bridge.Output

/-!
Prove2Me indexes the reference by `Fin m` and places it before the data.
We transport the density-state tests back to any finite reference register.
-/

noncomputable section
namespace LinearQFT.Bridge
open Matrix QAlgorithms ConstOverheadCompile.Main AdaptiveCircuit
open scoped Matrix ComplexOrder

private theorem undo {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {U : Op A B} (h : IsIso U) (X : Sq A) : Uᴴ * (U * X * Uᴴ) * U = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.gram, Matrix.one_mul,
    Matrix.mul_assoc, h.gram, Matrix.mul_one]

private theorem pull_test {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {U : Op A B} (hu : IsIso U) {X Y : Sq A} {δ : ℝ}
    (h : TraceLE (U * X * Uᴴ - U * Y * Uᴴ) δ) : TraceLE (X - Y) δ := by
  have hv := hu.op.adjoint zero_le_one
  have ht := h.sandwich hv hv zero_le_one zero_le_one
  rwa [conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
    undo hu, undo hu, one_mul, one_mul, one_mul] at ht

private theorem reindex_ref {n m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (e : R ≃ Fin m) (F : Process (Word n) (Word n)) (X : Sq (Word n × R)) :
    let V := perm (Equiv.prodCongr (Equiv.refl (Word n)) e)
    (F.withRef (Fin m)).act (V * X * Vᴴ) = V * (F.withRef R).act X * Vᴴ := by
  intro V
  have hV : Vᴴ * V = 1 := (perm_iso _).gram
  have hK (K : Sq (Word n)) : V * onLeft K R * Vᴴ = onLeft K (Fin m) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [perm_conj]
    change onLeft K R (i,e.symm x) (j,e.symm y) = _
    simp [onLeft_apply]
  unfold Process.act
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Process.withRef, ← hK, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, (Matrix.mul_assoc Vᴴ V _).symm, hV, Matrix.one_mul]

/-- Reindex the reference with `V` and convert to the compiler's coordinates
with `U`. Undoing both permutations preserves the trace-distance bound. -/
theorem native_tests {n : ℕ} {F G : Process (Word n) (Word n)} {δ : ℝ}
    (h : DiamondClose (native F) (native G) δ) :
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Sq (Word n × R)),
      Density X → TraceLE ((F.withRef R).act X - (G.withRef R).act X) δ := by
  intro R _ _ X hX
  let e := Fintype.equivFin R
  let V := perm (Equiv.prodCongr (Equiv.refl (Word n)) e)
  let U := perm (coords n (Fintype.card R))
  have hV : IsIso V := perm_iso _
  have hU : IsIso U := perm_iso _
  have hY := (Process.TP.single hV).density hX
  have hZ := (Process.TP.single hU).density hY
  rw [Process.single_act, Process.single_act] at hZ
  have ht := (NormCheck.standard _ _).mpr (h _ _ ⟨hZ.positive, hZ.trace⟩)
  rw [native_perm, native_perm, undo hU, reindex_ref e, reindex_ref e] at ht
  exact pull_test hV (pull_test hU ht)

end LinearQFT.Bridge
