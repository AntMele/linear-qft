import HexagonV2.Twice.Scalar

/-!
# Reading a Fourier label without disturbing its state

Use a uniform probe and subtract it from the Fourier register.
The probe now carries a second Fourier state. Apply the inverse of
the word preparation only to the probe, keeping the data unchanged.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


def probeShift (A B : Type) [AddCommGroup A] : Equiv.Perm (A × A × B) where
  toFun := fun p => (p.1 - p.2.1,p.2)
  invFun := fun p => (p.1 + p.2.1,p.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

def reader (U : Sq (ListWord I s × B)) : Sq (ListWord I s × ListWord I s × B) :=
  onRight _ Uᴴ * (perm (probeShift _ _) * onRight (ListWord I s) (onLeft (plusWords I s) B))

theorem reader_iso {U : Sq (ListWord I s × B)} (hu : IsIso U) : IsIso (reader U) :=
  ((adj_iso hu).onRight _).mul ((perm_iso _).mul ((plus_iso.onLeft B).onRight _))

def answers (U : Sq (ListWord I s × B)) (b : B) :=
  Uᴴ * (init (ListWord I s) b * transform I s)

theorem answers_iso {U : Sq (ListWord I s × B)} (hu : IsIso U) (b : B) :
    IsIso (answers U b) :=
  (adj_iso hu).mul ((init_iso _).mul transform_iso)

omit [DecidableEq I] in
theorem split_label (x y z : ListWord I s) :
    transform I s (x+y) z * plusWords I s y 0 = transform I s x z * transform I s y z := by
  simp only [transform_entry,plus_entry,dotProduct_add,χ_add]; ring

theorem prepare_label (b : B) (x y z : ListWord I s) (c : B) :
    (perm (probeShift (ListWord I s) B) * (onRight (ListWord I s) (onLeft (plusWords I s) B) *
      (init (ListWord I s) ((0:ListWord I s),b) * transform I s))) (x,y,c) z =
      transform I s x z * (init (ListWord I s) b * transform I s) (y,c) z := by
  rw [perm_mul,← Matrix.mul_assoc,Matrix.mul_apply,init_mul]
  have he (r : ListWord I s) :
      (onRight (ListWord I s) (onLeft (plusWords I s) B) * init (ListWord I s) ((0:ListWord I s),b))
        (x+y,y,c) r = if x+y=r then (if c=b then plusWords I s y 0 else 0) else 0 := by
    rw [mul_init,onRight_apply,onLeft_apply]
  change ∑ r, (onRight (ListWord I s) (onLeft (plusWords I s) B) * init (ListWord I s) ((0:ListWord I s),b)) (x+y,y,c) r * transform I s r z = _
  simp_rw [he,ite_mul,zero_mul]
  rw [sum_ite_eq,if_pos (mem_univ _)]
  by_cases h : c=b
  · rw [if_pos h,if_pos h,mul_comm,split_label]
  · simp [h]

theorem reads (U : Sq (ListWord I s × B)) (b : B) (x z : ListWord I s) (w : ListWord I s × B) :
    (reader U * (init (ListWord I s) ((0:ListWord I s),b) * transform I s)) (x,w) z =
      transform I s x z * answers U b w z := by
  rw [reader,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [onRight_apply,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,mem_univ,if_true]
  rw [answers,Matrix.mul_apply,Finset.mul_sum]
  apply sum_congr rfl
  rintro ⟨y,c⟩ _
  rw [prepare_label]
  ring

end HexagonV2.Erase
