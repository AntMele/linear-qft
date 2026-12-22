import HexagonV2.Checks.Coherent
import UnitaryQFT.Quantum.Flags

/-!
# Marking rejection and undoing the computation

A separate flag keeps the rejection bit. On returning all workspace
to zero, the block is V† P V, where V is the forward isometry and P
keeps precisely the accepted outcomes.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def mark (accept : B → Bool) : Equiv.Perm (B × Bool) where
  toFun := fun x => (x.1, x.2 ^^ !(accept x.1))
  invFun := fun x => (x.1, x.2 ^^ !(accept x.1))
  left_inv := by intro; simp
  right_inv := by intro; simp

def filterBlock (accept : B → Bool) (V : Op A B) :=
  Vᴴ * diagonal (fun x => if accept x then (1:ℂ) else 0) * V

def flagged (accept : B → Bool) (U : Sq B) : Sq (B × Bool) :=
  (onLeft U Bool)ᴴ * perm (mark accept) * onLeft U Bool

theorem flagged_iso (accept : B → Bool) {U : Sq B} (h : IsIso U) :
    IsIso (flagged accept U) :=
  ((adj_iso (h.onLeft Bool)).mul (perm_iso _)).mul (h.onLeft Bool)

theorem marked_block (accept : B → Bool) :
    zeroBlock (init B false) (perm (mark accept)) =
      diagonal (fun i => if accept i then (1:ℂ) else 0) := by
  ext i j
  rw [Taylor.init_entry]
  by_cases h : i = j <;> simp [perm,mark,diagonal,h]

omit [DecidableEq A] [Fintype A] in
theorem flagged_block (accept : B → Bool) (U : Sq B) (J : Op A B) :
    zeroBlock (init B false * J) (flagged accept U) = filterBlock accept (U * J) := by
  have he : onLeft U Bool * (init B false * J) = init B false * (U * J) := by
    rw [← Matrix.mul_assoc,extend_init,Matrix.mul_assoc]
  have h (V : Sq (B × Bool)) :
      zeroBlock (init B false * J) ((onLeft U Bool)ᴴ * V * onLeft U Bool) =
      zeroBlock (init B false * (U * J)) V := by
    rw [← he,zeroBlock,zeroBlock,conjTranspose_mul]
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [flagged,h,filterBlock,← marked_block]
  simp only [zeroBlock,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq A] in
theorem block_change (accept : B → Bool) (V : Op A B) (F : Sq A) :
    Fᴴ * filterBlock accept V * F = filterBlock accept (V * F) := by
  simp only [filterBlock,conjTranspose_mul,Matrix.mul_assoc]

theorem filter_diagonal {F : Sq A} (hF : IsIso F) (V : Op A (A × B))
    (v : A → Ket B) (hv : ∀ a i x, V (a,i) x = F a x * v x i) (accept : B → Bool) :
    filterBlock (fun p => accept p.2) V = diagonal
      (fun x => ((∑ i, if accept i then ‖v x i‖^2 else 0 : ℝ) : ℂ)) := by
  ext y x
  rw [filterBlock,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  have h (i : B) :
      ∑ a, (Vᴴ * diagonal (fun p : A × B => if accept p.2 then (1:ℂ) else 0)) y (a,i) *
        V (a,i) x =
      if accept i then (Fᴴ * F) y x * (conj (v y i) * v x i) else 0 := by
    cases ha : accept i
    · simp [Matrix.mul_diagonal,ha]
    · simp only [Matrix.mul_diagonal,conjTranspose_apply,Complex.star_def,hv,ha,
        if_true,mul_one,map_mul]
      simp only [Matrix.mul_apply,sum_mul,conjTranspose_apply,Complex.star_def]
      exact sum_congr rfl fun _ _ => by ring
  simp_rw [h,hF.gram]
  by_cases hxy : y=x
  · subst y
    simp [Complex.conj_mul',apply_ite Complex.ofReal]
  · simp [hxy,diagonal]

end HexagonV2.Checks
