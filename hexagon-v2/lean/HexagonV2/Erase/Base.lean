import HexagonV2.Erase.ReadingRate

/-!
# Preparing a transform and erasing the input

The two active words come first. The reader writes its estimate into
a separate register, subtracts it from the old word and reverses the
estimate. The layout puts the Fourier result back on the input wires.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


def atPair (D : Type) [DecidableEq D] [Fintype D] (U : Sq (A × A)) : Sq (A × A × D) :=
  reorder (Equiv.prodAssoc A A D).symm (onLeft U D)

theorem atPair_iso {U : Sq (A × A)} (hu : IsIso U) : IsIso (atPair B U) :=
  reorder_iso _ (hu.onLeft _)

theorem atPair_entry (U : Sq (A × A)) (x y z u : A) (b c : B) :
    atPair B U (y,z,c) (x,u,b) = if c=b then U (y,z) (x,u) else 0 := by
  rw [atPair,reorder_entry]
  exact onLeft_apply U _ _ _ _

def inputWires (A D : Type) : (A × A × D) ≃ (A × D) × A where
  toFun := fun p => (p.2,p.1)
  invFun := fun p => (p.2,p.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def outputWires (A D : Type) : ((A × D) × A) ≃ A × A × D where
  toFun := fun p => (p.1.1,p.2,p.1.2)
  invFun := fun p => ((p.1,p.2.2),p.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def finish (U : Sq (ListWord I s × B)) :=
  perm (outputWires _ _) * clear (reader U) (fun p => p.2.1) * perm (inputWires _ _)

theorem finish_iso {U : Sq (ListWord I s × B)} (hu : IsIso U) :
    IsIso (finish U) :=
  ((perm_iso _).mul (clear_iso (reader_iso hu) _)).mul (perm_iso _)

theorem finish_entry (U : Sq (ListWord I s × B)) (x y z u : ListWord I s)
    (b c : ListWord I s × B) :
    finish U (z,u,c) (x,y,b) = clear (reader U) (fun p => p.2.1) ((z,c),u) ((y,b),x) := by
  rw [finish,Matrix.mul_assoc,perm_mul]
  simp [Matrix.mul_apply,perm,inputWires,outputWires,mul_ite]

def initial (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) :=
  productPhase I s * onRight (ListWord I s) (plusWords I s)

theorem initial_entry (x z u : ListWord I s) :
    initial I s (u,z) (x,0) = if u=x then transform I s z x else 0 := by
  rw [initial,productPhase,Matrix.diagonal_mul,onRight_apply,wave_sum]
  by_cases h : u=x
  · subst u; rw [wave_symm]; simp [mul_comm]
  · simp [h]

def base (U : Sq (ListWord I s × B)) :=
  finish U * atPair (ListWord I s × B) (initial I s)

theorem base_iso {U : Sq (ListWord I s × B)} (hu : IsIso U) :
    IsIso (base U) :=
  (finish_iso hu).mul (atPair_iso (product_iso.mul (plus_iso.onRight _)))

theorem base_entry (U : Sq (ListWord I s × B)) (b : B) (z x : ListWord I s) :
    base U (z,0,0,b) (x,0,0,b) = transform I s z x * ↑(hit U b x) := by
  rw [base,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Fintype.sum_prod_type,atPair_entry,initial_entry,finish_entry,mul_ite,
    mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    mem_univ,if_true]
  exact erased U b x z

end HexagonV2.Erase
