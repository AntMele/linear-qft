import HexagonV2.Erase.Reader

/-!
# Clearing the original register

A reversible subtraction zeros the old register exactly on correct
estimates. Compute the matrix element from input x to output zero
before undoing the label reader.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


variable [AddCommGroup A]

def subtract (f : B → A) : Equiv.Perm (B × A) where
  toFun := fun p => (p.1,p.2 - f p.1)
  invFun := fun p => (p.1,p.2 + f p.1)
  left_inv := by intro; simp
  right_inv := by intro; simp

def clear (U : Sq B) (f : B → A) :=
  onLeft Uᴴ A * perm (subtract f) * onLeft U A

theorem clear_iso {U : Sq B} (h : IsIso U) (f : B → A) : IsIso (clear U f) :=
  (((adj_iso h).onLeft _).mul (perm_iso _)).mul (h.onLeft _)

omit [AddCommGroup A] in
theorem slice_entry (V : Sq (B × A)) (x y : A) (b c : B) :
    ((init B y)ᴴ * V * init B x) c b = V (c,y) (b,x) := by
  simp [Matrix.mul_apply, init, appendKet, Fintype.sum_prod_type, ite_mul, mul_ite,
    apply_ite (starRingEnd ℂ)]

theorem zeros_test (f : B → A) (x : A) :
    (init B (0:A))ᴴ * perm (subtract f) * init B x =
      diagonal (fun i => if decide (f i=x) then (1:ℂ) else 0) := by
  ext i j
  rw [slice_entry]
  by_cases h : i=j
  · subst i
    have ht : 0 = x - f j ↔ f j = x := eq_comm.trans (sub_eq_zero.trans eq_comm)
    simp [perm,subtract,diagonal,ht]
  · simp [perm,subtract,diagonal,h]

theorem clear_filter (U : Sq B) (f : B → A) (x : A) :
    (init B (0:A))ᴴ * clear U f * init B x =
      filterBlock (fun j => decide (f j=x)) U := by
  rw [filterBlock,← zeros_test,clear]
  simp only [Matrix.mul_assoc,extend_init]
  simp only [← Matrix.mul_assoc,init_onLeft]

theorem erase_filter (U : Sq (A × B)) (g : B → A) (b : B) (x : A) :
    (init A b)ᴴ * ((init (A × B) (0:A))ᴴ * clear U (fun p => g p.2) * init (A × B) x) *
      init A b =
      filterBlock (fun j => decide (g j.2=x)) (U * init A b) := by
  rw [clear_filter]
  simp only [filterBlock,conjTranspose_mul,Matrix.mul_assoc]

end HexagonV2.Erase
