import LinearQFT.Resource.Basis

/-! Modular shifts and phase corrections. The order in the labeled
resource is ZᵤTᵥ, so the shift acts first. -/

noncomputable section
namespace LinearQFT

open Matrix Finset

theorem onRight_mulVec {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (U : Op B C) (x : Ket (A × B)) (i : A) (y : C) :
    (onRight A U *ᵥ x) (i,y) = (U *ᵥ (fun j => x (i,j))) y := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, onRight_apply, ite_mul]

namespace Resource

variable {p : ℕ}

def shift (a : Word p) : Sq (Word p) := perm (Equiv.addRight a)
def clock (a : Word p) : Sq (Word p) := diagonal fun x => χ (a*x)

theorem shift_apply (a : Word p) (x : Ket (Word p)) (y : Word p) :
    (shift a *ᵥ x) y = x (y-a) := by
  rw [shift, perm_apply]
  simp [sub_eq_add_neg]

theorem clock_apply (a : Word p) (x : Ket (Word p)) (y : Word p) :
    (clock a *ᵥ x) y = χ (a*y) * x y := diag_vec _ _ _

theorem shift_iso (a : Word p) : IsIso (shift a) := perm_iso _
theorem clock_iso (a : Word p) : IsIso (clock a) := diagonal_iso fun _ => norm_χ _

def omega (p : ℕ) : Ket (Pair p) := fun z => if z.2 = z.1 then sc p else 0

theorem choi_eq (p : ℕ) : onRight (Word p) (qft p) *ᵥ omega p = choi p := by
  funext ⟨x,y⟩
  rw [onRight_mulVec, choi_apply]
  simp [omega, mulVec, dotProduct, mul_ite, qft_apply, invM, ← sc_mul]
  ring

theorem labeled_weyl (u v : Word p) :
    onRight (Word p) (clock u * shift v) *ᵥ choi p = labeled (u,v) := by
  funext ⟨x,y⟩
  rw [onRight_mulVec, ← mulVec_mulVec, clock_apply, shift_apply]
  simp only [choi_apply, labeled]
  rw [mul_left_comm _ (invM p), ← χ_add]
  congr 2
  ring

def correct (l : Label p) : Sq (Pair p) :=
  onRight (Word p) (shift (-l.2) * clock (-l.1))

theorem correct_iso (l : Label p) : IsIso (correct l) :=
  ((shift_iso _).mul (clock_iso _)).onRight _

theorem corrected (l e : Label p) :
    correct e *ᵥ labeled l =
      χ ((l.1 - e.1) * e.2) • labeled (l - e) := by
  funext ⟨x,y⟩
  rw [correct, onRight_mulVec, ← mulVec_mulVec, shift_apply, clock_apply]
  simp only [Pi.smul_apply, smul_eq_mul, labeled, Prod.fst_sub, Prod.snd_sub]
  rw [mul_left_comm _ (invM p), mul_left_comm _ (invM p), ← χ_add, ← χ_add]
  congr 2
  ring

theorem corrected_self (l : Label p) : correct l *ᵥ labeled l = choi p := by
  rw [corrected, sub_self, zero_mul, χ_zero, one_smul, sub_self]
  rfl

/-- Uₐᵦ = (Zᵦ ⊗ Tᵦ)(Tₐ ⊗ Zₐ). -/
def randomize (z : Pair p) : Sq (Pair p) :=
  onLeft (clock z.2) (Word p) * (onRight (Word p) (shift z.2) *
    (onLeft (shift z.1) (Word p) * onRight (Word p) (clock z.1)))

theorem randomize_iso (z : Pair p) : IsIso (randomize z) :=
  ((clock_iso _).onLeft _).mul (((shift_iso _).onRight _).mul
    (((shift_iso _).onLeft _).mul ((clock_iso _).onRight _)))

theorem eigen (z : Pair p) (l : Label p) :
    randomize z *ᵥ labeled l = osc z l • labeled l := by
  funext ⟨x,y⟩
  simp only [randomize, ← mulVec_mulVec, onLeft_mulVec, onRight_mulVec, clock_apply,
    shift_apply, Pi.smul_apply, smul_eq_mul, labeled, osc]
  rw [mul_left_comm _ (invM p), mul_left_comm _ (invM p), mul_left_comm _ (invM p)]
  simp only [← χ_add]
  congr 2
  ring

end Resource
end LinearQFT
