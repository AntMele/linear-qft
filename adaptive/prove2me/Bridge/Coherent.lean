import Bridge.Coordinates

/-! Translate a coherent subroutine while leaving the spectator R untouched. -/
noncomputable section
namespace LinearQFT.Bridge
open Circuit Matrix QAlgorithms

variable {A B C R : Type} [Reg A] [Reg B] [Reg C] [Reg R]
  [Fintype A] [Fintype B] [Fintype C] [Fintype R]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq R]
  {w g a P : ℕ}

theorem init_eq (x : Place w (A × R)) (y : Place w ((A × B) × R))
    (h : ∀ a r, loc y ((a,zeros B),r) = loc x (a,r)) :
    enc y * onLeft (zeroIn A B) R = enc x := by
  ext i ⟨a,r⟩
  rw [left_entry,Fintype.sum_prod_type]
  simp [zeroIn,appendKet,Matrix.of_apply,basis,enc,col,h,mul_ite,Pi.single_apply]

def Coherent (U : Sq A) (g a : ℕ) : Prop :=
  ∀ {R : Type} [Reg R] [Fintype R] [DecidableEq R] {w : ℕ},
    width A + a + width R ≤ w → ∀ x : Place w (A × R),
      Step (enc x) (enc x * onLeft U R) g

theorem coherent {U : Sq A} (h : Gates P U g a) : Coherent U g a := by
  induction h with
  | @skip A _ _ _ =>
    intro R _ _ _ w _ x
    have e : onLeft (1 : Sq A) R = (1 : Sq (A × R)) := by
      ext ⟨i,j⟩ ⟨k,l⟩
      by_cases hj : j = l <;> simp [onLeft_apply,Matrix.one_apply,hj]
    rw [e,Matrix.mul_one]
    exact .refl _
  | H =>
    intro R _ _ _ w _ x
    exact small_gate hadamard_iso (by simp) x
  | X =>
    intro R _ _ _ w _ x
    exact small_gate (perm_iso flipBit) (by simp) x
  | phase t hp =>
    intro R _ _ _ w _ x
    exact small_gate (Gates.phase t hp).iso (by simp) x
  | cnot =>
    intro R _ _ _ w _ x
    exact small_gate (perm_iso cx) (by simp) x
  | @mul A _ _ _ U V g k a b hv hu iv iu =>
    intro R _ _ _ w hw x
    have H := (iu (by omega) x).then ((iv (by omega) x).mul (onLeft U R))
    rw [Matrix.mul_assoc, left_mul, Nat.add_comm g k] at H
    exact H
  | @left A _ _ _ U g a h B _ _ _ ih =>
    intro R _ _ _ w hw x
    rw [width_prod] at hw
    have H := ih (R := B × R) (w := w) (by rw [width_prod]; omega) (nest x)
    have H' := H.mul (pull (Equiv.prodAssoc A B R))
    have hx : unnest (nest x) = x := by ext ((i|i)|i) <;> rfl
    rwa [nest_in,nest_out,hx] at H'
  | @view A B _ _ _ _ _ _ U g a h e he ih =>
    intro R _ _ _ w hw x
    obtain ⟨y,_,hy⟩ := relabel_left he x
    rw [eq_width e] at hw
    have H := (ih hw y).mul (pull (fun p : B × R => (e p.1,p.2)))
    have hh : ∀ p : B × R, loc y (e p.1,p.2) = loc x p := fun p => hy _ _
    rwa [enc_pull hh, view_out U e e hy] at H
  | @clean A B _ _ _ _ _ _ U V g a hv restored ih =>
    intro R _ _ _ w hw x
    obtain ⟨y,_,hy⟩ := fresh x B (by omega)
    have H := (ih (R := R) (w := w) (by rw [width_prod]; omega) y).mul (onLeft (zeroIn A B) R)
    rw [init_eq x y hy,Matrix.mul_assoc,left_mul,restored,← left_mul,← Matrix.mul_assoc,
      init_eq x y hy] at H
    exact H.mono (by omega)
  | mono _ hg ha ih =>
    intro R _ _ _ w hw x
    exact (ih (by omega) x).mono hg

end LinearQFT.Bridge
