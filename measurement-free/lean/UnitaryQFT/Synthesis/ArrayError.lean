import UnitaryQFT.Synthesis.Direct

/-! Telescoping the error of parallel contractions in the Euclidean
operator norm. Each extra register adds at most one copy of the error. -/
noncomputable section
namespace UnitaryQFT.Twirl
open Matrix LinearQFT LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private theorem contract_view (X : Sq A) (hx : ‖X‖ ≤ 1) (e : B ≃ A) :
    ‖X.submatrix e e‖ ≤ 1 := by
  apply (op_norm_iff _ (by norm_num : (0:ℝ) ≤ 1)).mp
  intro v
  rw [submatrix_mulVec_equiv, Function.comp_def, len_reindex]
  simpa only [Function.comp_def,len_reindex] using
    (op_norm_iff X (by norm_num : (0:ℝ) ≤ 1)).mpr hx (v ∘ e.symm)

private theorem contract_left {X : Sq A} (hx : ‖X‖ ≤ 1) (D : Type) [Fintype D]
    [DecidableEq D] : ‖onLeft X D‖ ≤ 1 :=
  (op_norm_iff _ zero_le_one).mp (((op_norm_iff _ zero_le_one).mpr hx).onLeft zero_le_one D)

private theorem contract_right (D : Type) [Fintype D] [DecidableEq D]
    {X : Sq A} (hx : ‖X‖ ≤ 1) : ‖onRight D X‖ ≤ 1 :=
  contract_view _ (contract_left hx D) (Equiv.prodComm _ _)

theorem copies_succ (r : ℕ) (X : Sq A) :
    copies (r+1) X = let e := (Fin.consEquiv (fun _ : Fin (r+1) => A)).symm
      (onRight A (copies r X) * onLeft X (Fin r → A)).submatrix e e := by
  ext x y
  change (∏ i : Fin (r+1), X (x i) (y i)) =
    (onRight A (copies r X) * onLeft X (Fin r → A))
      (x 0, fun i => x i.succ) (y 0, fun i => y i.succ)
  rw [separate_entry,Fin.prod_univ_succ]
  rfl

theorem copies_contract {X : Sq A} (hx : ‖X‖ ≤ 1) (r : ℕ) : ‖copies r X‖ ≤ 1 := by
  induction r with
  | zero =>
    have he : copies 0 X = 1 := by
      unfold copies
      rw [show (fun _ : Fin 0 => X) = (fun _ => 1) from funext (fun i => Fin.elim0 i),
        parallel_one]
    rw [he]
    exact iso_op_le iso_one
  | succ r ih =>
    rw [copies_succ]
    refine contract_view _ ((norm_mul_le _ _).trans ?_) _
    exact mul_le_one₀ (contract_right A ih) (norm_nonneg _) (contract_left hx _)

theorem copies_error {X Y : Sq A} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (r : ℕ) :
    ‖copies r X - copies r Y‖ ≤ (r:ℝ)*‖X-Y‖ := by
  induction r with
  | zero =>
    have he : copies 0 X = copies 0 Y :=
      congrArg parallel (show (fun _ : Fin 0 => X) = (fun _ => Y) from funext (fun i => Fin.elim0 i))
    simp [he]
  | succ r ih =>
    let e := (Fin.consEquiv (fun _ : Fin (r+1) => A)).symm
    let U := onRight A (copies r X)
    let V := onRight A (copies r Y)
    let S := onLeft X (Fin r → A)
    let T := onLeft Y (Fin r → A)
    have h₁ : 0 ≤ (r:ℝ)*‖X-Y‖ := by positivity
    have h₂ := norm_nonneg (X-Y)
    have hu : ‖U-V‖ ≤ (r:ℝ)*‖X-Y‖ :=
      (operator_error_iff _ _ h₁).mp (((operator_error_iff _ _ h₁).mpr ih).onRight h₁ A)
    have hs : ‖S-T‖ ≤ ‖X-Y‖ :=
      (operator_error_iff _ _ h₂).mp (((operator_error_iff _ _ h₂).mpr le_rfl).onLeft h₂ _)
    have hd := add_nonneg h₁ h₂
    rw [copies_succ,copies_succ,Nat.cast_succ,add_mul,one_mul]
    apply (operator_error_iff _ _ hd).mp
    apply Near.coords (U:=U*S) (V:=V*T) _ e e
    apply (operator_error_iff _ _ hd).mpr
    rw [show U*S - V*T = (U-V)*S + V*(S-T) by rw [sub_mul,mul_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (contract_left hx _)).trans hu))
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (contract_right A (copies_contract hy r))).trans hs)))

end UnitaryQFT.Twirl
