import HexagonV2.Erase.Shifts

/-!
# Undoing the uniform shift

Both the preparation and its inverse are explicit. The clean block is
exactly the transform times the average read probability.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


def across (U : Sq (ListWord I s × B)) :=
  (onLeft (plusWords I s) B)ᴴ * U * onLeft (plusWords I s) B

theorem across_iso {U : Sq (ListWord I s × B)} (hu : IsIso U) : IsIso (across U) :=
  ((adj_iso (plus_iso.onLeft B)).mul hu).mul (plus_iso.onLeft B)

theorem across_sum (U : Sq (ListWord I s × B)) (b c : B)
    (h : ∀ a d, a ≠ d → U (a,c) (d,b) = 0) :
    across U (0,c) (0,b) = (Fintype.card (ListWord I s):ℂ)⁻¹ * ∑ a, U (a,c) (a,b) := by
  have he (d : ListWord I s) :
      ((onLeft (plusWords I s) B)ᴴ * U) (0,c) (d,b) =
        conj (plusWords I s d 0) * U (d,c) (d,b) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single d]
    · simp [conjTranspose_apply,onLeft_apply,apply_ite (starRingEnd ℂ),ite_mul]
    · intro a _ ha; simp [onLeft_apply,apply_ite (starRingEnd ℂ),ite_mul,h a d ha]
    · simp
  rw [across,Matrix.mul_apply,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro a _
  have hn := cancellation (I:=I) (s:=s) a 0
  rw [transform_entry,zero_dotProduct,χ_zero,mul_one,wave,dotProduct_zero,χ_zero,mul_one] at hn
  simp only [onLeft_apply,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true,he]
  rw [← hn,plus_entry]
  ring

def switch (A B : Type) : Equiv.Perm (A × A × B) where
  toFun := fun p => (p.2.1,p.1,p.2.2)
  invFun := fun p => (p.2.1,p.1,p.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def randomShift (U : Sq (ListWord I s × B)) :=
  reorder (switch _ _) (across (adjusted U))

theorem randomShift_iso {U : Sq (ListWord I s × B)} (hu : IsIso U) :
    IsIso (randomShift U) :=
  reorder_iso _ (across_iso (adjusted_iso hu))

theorem average_entry (U : Sq (ListWord I s × B)) (b c : B) (x z : ListWord I s) :
    randomShift U (z,0,c) (x,0,b) =
      (Fintype.card (ListWord I s):ℂ)⁻¹ * ∑ a, adjusted U (a,z,c) (a,x,b) := by
  rw [randomShift,reorder_entry]
  apply across_sum (adjusted U) (x,b) (z,c)
  intro a d ha; rw [adjusted_entry,if_neg ha]

def eraseUnit (U : Sq (ListWord I s × B)) := randomShift (base U)

def eraseStart (I : Type) (s : ℕ) (b : B) :
    ListWord I s × ListWord I s × ListWord I s × B := (0,0,0,b)

theorem erase_iso {U : Sq (ListWord I s × B)} (hu : IsIso U) :
    IsIso (eraseUnit U) := randomShift_iso (base_iso hu)

theorem shifted_block (U : Sq (ListWord I s × B)) (b : B) :
    zeroBlock (init (ListWord I s) (eraseStart I s b)) (eraseUnit U) =
       (avg (hit U b) : ℂ) • transform I s := by
  ext z x
  rw [Taylor.init_entry,eraseUnit,eraseStart,average_entry]
  simp_rw [shift_fixed]
  rw [← mul_sum,Matrix.smul_apply,smul_eq_mul,avg,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_sum]
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun u => (hit U b u : ℂ))]
  simp only [Equiv.coe_addLeft]
  ring

end HexagonV2.Erase
