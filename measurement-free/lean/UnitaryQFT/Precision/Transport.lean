import UnitaryQFT.Precision.Probe

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! Transfer the gate-list bound to arbitrary register layouts. The
scratch wires used when compiling a circuit may be as numerous as needed. -/

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U : Sq A}
  {g a n : ℕ} {p : Assembly.Layout A n a} {c : A → Bits n}

theorem alphabet_of_discrete (h : Discrete U g) : ∃ a, Alphabet U g a := by
  induction h with
  | skip => exact ⟨_,.skip⟩
  | had => exact ⟨_,.had⟩
  | piOverFour => exact ⟨_,.piOverFour⟩
  | cnot => exact ⟨_,.cnot⟩
  | mul _ _ ih ih' =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ih'
    exact ⟨_,.mul h k⟩
  | left _ _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,h.left _⟩
  | view _ he ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,h.view he⟩
  | clean _ he ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,h.clean he⟩
  | mono _ hg ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,h.mono hg le_rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem encoded_flip (h : Assembly.Holds p c) (P : Probe A) (x : A) :
    c (P.flip x) = toggle (p.data P.wire) (c x) := by
  funext j
  by_cases hj : ∃ i, p.data i = j
  · obtain ⟨i,rfl⟩ := hj
    by_cases hi : i = P.wire
    · subst i; rw [toggle_self,h.read,h.read,P.change]
    · rw [toggle_other (p.one.ne hi),h.read,h.read,P.fixed x _ hi]
  · push Not at hj
    rw [toggle_other (Ne.symm (hj P.wire))]
    exact h.extra _ _ _ hj

omit [DecidableEq A] in
theorem encoded_entry (h : Assembly.Holds p c) {l : List (Gate n)}
    (he : run l * move c = move c * U) (x y : A) :
    run l (c y) (c x) = U y x := by
  rw [← move_col (run l) c,he,Matrix.mul_apply]
  rw [Finset.sum_eq_single y]
  · simp [move]
  · intro j _ hj; simp [move,h.injective.ne (Ne.symm hj)]
  · simp

omit [DecidableEq A] in
theorem encoded_changes (h : Assembly.Holds p c) {l : List (Gate n)}
    (he : run l * move c = move c * U) :
    ∃ S : Finset (Pos A), S.card ≤ (wires l).card ∧ Changes U S := by
  let S := univ.filter (fun j => p.data j ∈ wires l)
  have hc : S.card ≤ (wires l).card := by
    refine card_le_card_of_injOn p.data ?_ p.one.injOn
    intro i hi; exact (mem_filter.mp hi).2
  refine ⟨S,hc,?_⟩
  intro y x hy i hi
  rw [←h.read,←h.read]
  exact fixed_outside l _ _ ((encoded_entry h he x y).symm ▸ hy)
    _ (fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))

theorem encoded_loss (h : Assembly.Holds p c) {l : List (Gate n)}
    (he : run l * move c = move c * U) (P : Probe A) (x : A) :
    loss P.op (U *ᵥ basis x) = risk (value false (run l *ᵥ basis (c x)) (p.data P.wire)).re := by
  let ψ := run l *ᵥ basis (c x)
  have he' : star (U *ᵥ basis x) ⬝ᵥ (P.op *ᵥ (U *ᵥ basis x)) =
      value false ψ (p.data P.wire) / (Real.sqrt D : ℂ) := by
    rw [P.matrix_element,value,Finset.sum_div]
    refine Fintype.sum_of_injective c h.injective _ _ ?_ ?_
    · intro y hy
      have hz : ψ y = 0 := by
        change (run l *ᵥ basis (c x)) y = _
        simp only [mul_basis]
        rw [← move_col (run l) c,he,Matrix.mul_apply]
        apply sum_eq_zero
        intro j _
        have hn : y ≠ c j := fun hj => hy ⟨j,hj.symm⟩
        simp [move,hn]
      rw [hz,mul_zero,zero_mul,zero_div]
    · intro y
      simp only [ψ,←encoded_flip h,h.read,mul_basis,encoded_entry h he,coeff]
      ring
  rw [loss,he',Complex.div_ofReal_re]; rfl

theorem circuit_gap (h : Discrete U g) (P : Probe A) (x : A) :
    ∃ S : Finset (Pos A), Changes U S ∧ S.card ≤ g ∧
      (2:ℝ)^S.card ≤ 2^(g+6) * loss P.op (U *ᵥ basis x) := by
  obtain ⟨a,ha⟩ := alphabet_of_discrete h
  let e := Assembly.pos A
  obtain ⟨l,hl,he⟩ := gate_list_with e ha
  have hc := initial_holds e a
  obtain ⟨S,hs,hS⟩ := encoded_changes hc he
  have hm : (wires l).card ≤ l.length :=
    (List.toFinset_card_le _).trans (count_marks _)
  refine ⟨S,hS,hs.trans (hm.trans hl),?_⟩
  rw [encoded_loss hc he]
  have hb := list_gap l (config e a x) ((initial e a).data P.wire)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans (hb.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (nonneg_of_mul_nonneg_right ((by positivity : (0:ℝ) ≤ 2^(wires l).card).trans hb)
        (by positivity))))

end UnitaryQFT.Precision
