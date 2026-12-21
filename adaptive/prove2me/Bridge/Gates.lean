import Bridge.Frame
import LinearQFT.Circuit.Gates

/-! One- and two-wire unitaries act on the specified positions of a frame.
Reordering the names of the wires costs nothing. -/
noncomputable section
namespace LinearQFT.Bridge
open Circuit Matrix QAlgorithms ConstOverheadCompile.Main

variable {A B C D R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype R] [DecidableEq R] {w : ℕ}

omit [Fintype A] [Fintype C] in
theorem left_mul (U : Op B C) (V : Op A B) :
    onLeft U R * onLeft V R = onLeft (U * V) R := by
  exact (Matrix.mul_kronecker_mul U V (1 : Sq R) (1 : Sq R)).symm.trans (by rw [one_mul]; rfl)

omit [Fintype A] in
theorem left_entry (M : Col (B × R) w) (U : Op A B) (i : Qubits w) (a : A) (r : R) :
    (M * onLeft U R) i (a,r) = ∑ b, M i (b,r) * U b a := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,onLeft_apply]

variable [Reg A] [Reg B] [Reg C] [Reg D] [Reg R]

theorem small_gate {U : Sq A} (h : IsIso U) (hk : width A = 1 ∨ width A = 2)
    (x : Place w (A × R)) : Step (enc x) (enc x * onLeft U R) 1 := by
  let r := (Fintype.equivFin (Pos A)).symm
  let e : A ≃ Qubits (width A) := Reg.enc.trans (Equiv.arrowCongr r.symm (Equiv.refl Bool))
  let G : Gate := ⟨width A,U.submatrix e.symm e.symm⟩
  have hG : G ∈ ArbGates := ⟨hk,Matrix.mem_unitaryGroup_iff'.mpr (h.coords e.symm e.symm).gram⟩
  let z : Fin (width A) ↪ Fin w := r.toEmbedding.trans (fst x)
  have read (a : A) (b : R) : (loc x (a,b) ∘ z) = e a := by
    funext j
    exact loc_on x (a,b) (Sum.inl (r j))
  have same (a b : A) (c : R) (i : Fin w) (hi : i ∉ Set.range z) :
      loc x (a,c) i = loc x (b,c) i := by
    by_cases hmem : i ∈ Set.range x
    · obtain ⟨j,rfl⟩ := hmem
      cases j with
      | inr j => simp
      | inl j =>
        exfalso
        apply hi
        exact ⟨r.symm j,congrArg (fun t => x (Sum.inl t)) (r.apply_symm_apply j)⟩
    rw [loc_off _ hmem,loc_off _ hmem]
  apply Step.gate ⟨G,hG,z⟩
  ext i ⟨a,c⟩
  rw [left_entry]
  change (embedOp _ z * col (loc x)) i _ = _
  rw [mul_col,embedOp,of_apply]
  let b := e.symm (i ∘ z)
  by_cases ho : ∀ j, j ∉ Set.range z → i j = loc x (a,c) j
  · have hi : i = loc x (b,c) := by
      funext j
      by_cases hj : j ∈ Set.range z
      · obtain ⟨t,rfl⟩ := hj
        exact congrFun ((read b c).trans (e.apply_symm_apply (i ∘ z))).symm t
      exact (ho _ hj).trans (same _ _ _ _ hj)
    rw [if_pos ho]
    change U b (e.symm (loc x (a,c) ∘ z)) = _
    rw [read,e.symm_apply_apply,Finset.sum_eq_single b]
    · simp [enc,col,hi]
    · intro d _ hd
      have hne : i ≠ loc x (d,c) := fun h' => hd (e.injective
        ((read d c).symm.trans ((congrArg (fun f => f ∘ z) (h'.symm.trans hi)).trans (read b c))))
      simp [enc,col,hne]
    · simp
  · rw [if_neg ho]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hne : i ≠ loc x (b,c) := by
      intro he
      exact ho (fun j hj => (congrFun he j).trans (same b a c j hj))
    simp [enc,col,hne]

end LinearQFT.Bridge
