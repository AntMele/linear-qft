import UnitaryQFT.Encoding.Scatter

/-! Compilation of every arithmetic network from the encoder proof.
A composition keeps all intermediate values until the final use. The
uncomputation cost is therefore proportional to the number of additions. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {s : ℕ}

omit [Fintype K] in
theorem apply_mul (B : Matrix K J ℤ) (A : Matrix J I ℤ) (x : I → Word s) :
    applyWords (B*A) x = applyWords B (applyWords A x) := by
  funext k
  simp only [applyWords, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [sum_comm]

omit [Fintype I] in
theorem apply_merge (A : Matrix I J ℤ) (B : Matrix I K ℤ) (x : J ⊕ K → Word s) :
    applyWords (stack Aᵀ Bᵀ)ᵀ x =
      applyWords A (x ∘ Sum.inl) + applyWords B (x ∘ Sum.inr) := by
  funext i
  simp only [applyWords, Fintype.sum_sum_type, transpose_apply, stack,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.add_apply]

variable [dI : DecidableEq I] [dJ : DecidableEq J] [DecidableEq K]

theorem join_proj :
    Projection (fun z : (J → Word s) × (K → Word s) => Sum.elim z.1 z.2) := by
  apply projArray
  rintro (j|k)
  · exact (projAt j).comp Projection.fst
  · exact (projAt k).comp Projection.snd

theorem add_arrays (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) :
    Computes (fun z : (I → Word s) × (I → Word s) => z.1 + z.2)
      (Fintype.card I * addBudget s) := by
  have hc := scatter (s := s) (univ : Finset I) id
    (fun i (z : (I → Word s) × (I → Word s)) => z.2 i) (fun i => (projAt i).comp
      (Projection.snd (A := I → Word s) (B := I → Word s))) Projection.fst
  rw [card_univ] at hc
  suffices (fun z : (I → Word s) × (I → Word s) => z.1 + z.2) =
      fun z => fun i => z.1 i + ∑ j : I, if i = id j then z.2 j else 0 by rw [this]; exact hc
  funext z i
  simp

/-- Gate and scratch costs of evaluating any network on arbitrary
projected words and restoring all temporary qubits after use. -/
theorem network {A : Matrix J I ℤ} {c : ℕ} (h : Network A c) (s : ℕ) :
    Computes (applyWords (s := s) A) (c * addBudget s) := by
  revert dI dJ
  induction h with
  | layer ha => intro _ _; exact layer _ ha s
  | @seq I J K _ _ _ A B a b _ _ ha hb =>
    intro _ _
    classical
    rw [Nat.add_mul, show applyWords (s := s) (B*A) =
      fun x => applyWords B (applyWords A x) from funext (apply_mul B A)]
    exact (@ha _ _).seq (@hb _ _)
  | @pair I J K _ _ _ A B a b _ _ ha hb =>
    intro _ dec
    classical
    have heal : dec = (fun a b => instDecidableEqSum a b) := Subsingleton.elim _ _
    subst dec
    have he : applyWords (s := s) (stack A B) =
        fun x => Sum.elim (applyWords A x) (applyWords B x) := by
      funext x j
      cases j <;> rfl
    rw [he, Nat.add_mul]
    exact ((@ha _ _).pair (@hb _ _)).map join_proj
  | @merge I J K _ _ _ A B a b _ _ ha hb =>
    intro dec _
    classical
    have heal : dec = (fun a b => instDecidableEqSum a b) := Subsingleton.elim _ _
    subst dec
    have pa : Projection (fun x : J ⊕ K → Word s => x ∘ Sum.inl) :=
      projArray fun j => projAt (Sum.inl j)
    have pb : Projection (fun x : J ⊕ K → Word s => x ∘ Sum.inr) :=
      projArray fun k => projAt (Sum.inr k)
    rw [show applyWords (s := s) (stack Aᵀ Bᵀ)ᵀ =
        fun x => applyWords A (x ∘ Sum.inl) + applyWords B (x ∘ Sum.inr)
        from funext (apply_merge A B), Nat.add_mul, Nat.add_mul]
    exact (((@ha _ _).pre pa).pair ((@hb _ _).pre pb)).seq (add_arrays I s)
  | mono _ h ih => intro _ _; exact (@ih _ _).mono (Nat.mul_le_mul_right _ h)

end UnitaryQFT.Encoding
