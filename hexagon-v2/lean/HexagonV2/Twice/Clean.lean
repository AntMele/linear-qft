import HexagonV2.Checks.Accuracy

/-!
# Including clean workspace in a label check

In addition to checking a Fourier label, both passes test that the
previous workspace has returned to its initial value. A separate flag
makes this a unitary circuit, even on an incorrect label.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

def reorder (e : A ≃ B) (U : Sq B) : Sq A := perm e.symm * U * perm e

theorem reorder_iso (e : A ≃ B) {U : Sq B} (h : IsIso U) : IsIso (reorder e U) :=
  ((perm_iso _).mul h).mul (perm_iso _)

omit [Fintype A] in
theorem reorder_entry (e : A ≃ B) (U : Sq B) (i j : A) :
    reorder e U i j = U (e i) (e j) := by
  rw [reorder,Matrix.mul_assoc,perm_mul]
  simp [Matrix.mul_apply,perm,mul_ite]

def rearrange (A B W : Type) : ((A × B) × (W × Bool)) ≃ (((A × W) × B) × Bool) where
  toFun := fun p => (((p.1.1,p.2.1),p.1.2),p.2.2)
  invFun := fun p => ((p.1.1.1,p.1.2),p.1.1.2,p.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def clean (Q : Sq (A × W)) (b : B) : Sq ((A × B) × (W × Bool)) :=
  reorder (rearrange A B W)
    (onLeft (onLeft Q B) Bool * perm (mark (fun p : (A × W) × B => decide (p.2 = b))))

theorem clean_iso {Q : Sq (A × W)} (h : IsIso Q) (b : B) : IsIso (clean Q b) :=
  reorder_iso _ (((h.onLeft B).onLeft Bool).mul (perm_iso _))

theorem clean_entry (Q : Sq (A × W)) (b : B) (w : W) (x y : A) (c d : B) :
    zeroBlock (init (A × B) (w,false)) (clean Q b) (x,c) (y,d) =
      if c=b ∧ d=b then Q (x,w) (y,w) else 0 := by
  rw [Taylor.init_entry,clean,reorder_entry]
  let e := mark (fun p : (A × W) × B => decide (p.2 = b))
  have hr (U : Sq (((A × W) × B) × Bool)) (i j) : (U * perm e) i j = U i (e j) := by
    simp [Matrix.mul_apply,perm,mul_ite]
  rw [hr]
  by_cases hd : d=b
  · subst d; simp [rearrange,mark,e,onLeft_apply]
  · simp [rearrange,mark,e,onLeft_apply,hd]

theorem clean_block (Q : Sq (A × W)) (b : B) (w : W) :
    zeroBlock (init (A × B) (w,false)) (clean Q b) =
      init A b * zeroBlock (init A w) Q * (init A b)ᴴ := by
  ext ⟨x,c⟩ ⟨y,d⟩
  rw [clean_entry]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [init_mul,conjTranspose_apply,Complex.star_def]
  simp only [Taylor.init_entry]
  by_cases hd : d=b <;> simp [hd,init,appendKet,mul_ite,apply_ite (starRingEnd ℂ)]

end HexagonV2.Twice
