import UnitaryQFT.Circuit.Routing

/-! Controlling a unitary preserves its joint error. The zero-control
branch is the identity on the data and on the entire work register. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def branches (f : Bool → Op A B) : Op (Bool × A) (Bool × B) :=
  of fun y x => if y.1 = x.1 then f y.1 y.2 x.2 else 0

def ctrl (U : Sq A) : Sq (Bool × A) := branches (fun c => if c then U else 1)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem branches_apply (f : Bool → Op A B) (c d : Bool) (i : B) (j : A) :
    branches f (c,i) (d,j) = if c = d then f c i j else 0 := by rfl

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem branches_vec (f : Bool → Op A B) (x : Ket (Bool × A)) (c : Bool) (i : B) :
    (branches f *ᵥ x) (c,i) = (f c *ᵥ (fun j => x (c,j))) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, branches_apply, ite_mul]

omit [DecidableEq A] [DecidableEq B] in
theorem branches_len (f : Bool → Op A B) (x : Ket (Bool × A)) :
    len (branches f *ᵥ x) ^ 2 = ∑ c, len (f c *ᵥ (fun j => x (c,j))) ^ 2 := by
  simp only [len_sq, Fintype.sum_prod_type, branches_vec]

theorem ctrl_iso {U : Sq A} (h : IsIso U) : IsIso (ctrl U) := by
  intro x
  apply len_eq_of_sq
  rw [ctrl, branches_len]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, one_mulVec]
  rw [h]
  simp [len_sq, Fintype.sum_prod_type]

omit [DecidableEq A] [DecidableEq B] in
theorem branches_near {f g : Bool → Op A B} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ c, Near (f c) (g c) d) : Near (branches f) (branches g) d := by
  have he : branches f - branches g = branches (f - g) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j <;> simp [branches_apply, h]
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hd (len_nonneg _))
  have hl : len x ^ 2 = ∑ c, len (fun j => x (c,j)) ^ 2 := by
    simp only [len_sq, Fintype.sum_prod_type]
  rw [he, branches_len, mul_pow, hl, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (len_nonneg _) (h c _) 2

def ctrlWork (W : Sq (A × B)) : Sq ((Bool × A) × B) :=
  (ctrl W).submatrix (Equiv.prodAssoc Bool A B) (Equiv.prodAssoc Bool A B)

theorem ctrl_input (W : Sq (A × B)) (z : B) :
    ctrlWork W * init (Bool × A) z =
    (branches (fun c => if c then W * init A z else init A z)).submatrix
      (Equiv.prodAssoc Bool A B) id := by
  ext ⟨⟨c,i⟩,e⟩ ⟨r,j⟩
  rw [mul_init]
  cases c <;> cases r <;> simp [ctrlWork, ctrl, branches_apply,
    Matrix.one_apply, init, appendKet, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite]
  split_ifs <;> simp_all

omit [Fintype B] in
theorem ctrl_output (U : Sq A) (z : B) :
    init (Bool × A) z * ctrl U =
    (branches (fun c => if c then init A z * U else init A z)).submatrix
      (Equiv.prodAssoc Bool A B) id := by
  ext ⟨⟨c,i⟩,e⟩ ⟨r,j⟩
  rw [init_mul]
  cases c <;> cases r <;> simp [ctrl, branches_apply, init_mul, Matrix.one_apply]
  simp [init, appendKet]
  split_ifs <;> simp_all

theorem ctrl_joint {U : Sq A} {W : Sq (A × B)} {z : B} {d : ℝ} (hd : 0 ≤ d)
    (h : Near (W * init A z) (init A z * U) d) :
    Near (ctrlWork W * init (Bool × A) z) (init (Bool × A) z * ctrl U) d := by
  rw [ctrl_input, ctrl_output]
  apply Near.coords _ (Equiv.prodAssoc Bool A B) (Equiv.refl _)
  apply branches_near hd
  intro c
  cases c
  · exact (near_self _).mono hd
  · exact h

theorem ctrl_mul (V U : Sq A) : ctrl (V * U) = ctrl V * ctrl U := by
  ext ⟨c,i⟩ ⟨r,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases c <;> cases r <;> simp [ctrl, branches_apply, Matrix.one_apply, ite_mul,
    Matrix.mul_apply]

omit [Fintype A] [Fintype B] in
theorem ctrl_view (U : Sq A) (e : B ≃ A) :
    ctrl (U.submatrix e e) = (ctrl U).submatrix
      ((Equiv.refl Bool).prodCongr e) ((Equiv.refl Bool).prodCongr e) := by
  ext ⟨c,i⟩ ⟨r,j⟩
  cases c <;> cases r <;> simp [ctrl, branches_apply, Matrix.one_apply]

omit [Fintype A] in
theorem ctrl_left (U : Sq A) (B : Type) [DecidableEq B] :
    ctrl (onLeft U B) = (onLeft (ctrl U) B).submatrix
      (Equiv.prodAssoc Bool A B).symm (Equiv.prodAssoc Bool A B).symm := by
  ext ⟨c,i,a⟩ ⟨r,j,b⟩
  cases c <;> cases r <;> simp [ctrl, branches_apply, onLeft_apply, Matrix.one_apply]
  all_goals by_cases h : a = b <;> simp [h]

end UnitaryQFT
