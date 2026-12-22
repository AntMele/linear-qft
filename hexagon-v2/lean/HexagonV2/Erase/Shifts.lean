import HexagonV2.Erase.Base

/-!
# Removing the dependence on the old label

The outer control is a shift a in uniform superposition. Add it before
the transform and undo its phase afterwards. This gives the very same
Fourier column for every shift. Only the read probability varies.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


variable [AddCommGroup A]

def plusFirst (A D : Type) [AddCommGroup A] : Equiv.Perm (A × A × D) where
  toFun := fun p => (p.1,p.2.1 + p.1,p.2.2)
  invFun := fun p => (p.1,p.2.1 - p.1,p.2.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

def translated (U : Sq (A × B)) :=
  onRight A U * perm (plusFirst A B)

theorem translated_entry (U : Sq (A × B)) (a d x y : A) (b c : B) :
    translated U (d,y,c) (a,x,b) = if d=a then U (y,c) (x+a,b) else 0 := by
  have he (e : Equiv.Perm (A × A × B)) (V : Sq (A × A × B)) (i j) :
      (V * perm e) i j = V i (e j) := by
    simp [Matrix.mul_apply,perm,mul_ite]
  rw [translated,he]
  exact onRight_apply _ _ _ _ _

def adjusted (U : Sq (ListWord I s × B)) :=
  atPair B (productPhase I s)ᴴ * translated U

theorem adjusted_iso {U : Sq (ListWord I s × B)} (hu : IsIso U) : IsIso (adjusted U) :=
  (atPair_iso (adj_iso product_iso)).mul ((hu.onRight _).mul (perm_iso _))

omit [AddCommGroup A] in
theorem diagonal_atPair (f : A × A → ℂ) :
    atPair B (diagonal f) =
      diagonal (fun x : A × A × B => f (x.1,x.2.1)) := by
  ext ⟨x,y,b⟩ ⟨z,u,c⟩
  rw [atPair_entry]
  by_cases hb : b=c <;> simp [diagonal,hb]

theorem adjusted_entry (U : Sq (ListWord I s × B)) (a d x y : ListWord I s) (b c : B) :
    adjusted U (d,y,c) (a,x,b) =
      if d=a then conj (wave a y) * U (y,c) (x+a,b) else 0 := by
  have hd : (productPhase I s)ᴴ =
      diagonal (fun z : Pair I s => conj (wave z.1 z.2)) := by
    ext i j; by_cases h : i=j
    · simp [productPhase,h]
    · simp [productPhase,diagonal,h,Ne.symm h]
  rw [adjusted,hd,diagonal_atPair,Matrix.diagonal_mul,
    translated_entry]
  by_cases h : d=a <;> simp [h]

theorem shift_fixed (U : Sq (ListWord I s × B)) (a x y : ListWord I s) (b : B) :
    adjusted (base U) (a,y,0,0,b) (a,x,0,0,b) = transform I s y x * ↑(hit U b (x+a)) := by
  rw [adjusted_entry,if_pos rfl,base_entry,transform_entry,transform_entry,
    add_dotProduct,χ_add,wave]
  have he : conj (χ (a ⬝ᵥ y)) * χ (a ⬝ᵥ y) = 1 := by rw [Complex.conj_mul',norm_χ]; simp
  linear_combination (∏ _ : I, sc s) * χ (x ⬝ᵥ y) * (hit U b (x+a) : ℂ) * he

end HexagonV2.Erase
