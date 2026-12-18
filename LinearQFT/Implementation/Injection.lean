import LinearQFT.Resource.Basis
import LinearQFT.Fourier.Measurement
import LinearQFT.Blocks.Layout

/-!
Figure 2(a). The two modular additions, computational readout of both halves
and the classically controlled phase corrections. The functions that specify
the addends will be instanced with shifts of individual data registers.
-/

noncomputable section
namespace LinearQFT
open Resource Matrix Finset

/-- Add an input-dependent value to another register. -/
def addInto {A B : Type} [AddGroup B] (f : A → B) : A × B ≃ A × B where
  toFun z := (z.1, z.2 + f z.1)
  invFun z := (z.1, z.2 - f z.1)
  left_inv z := by simp
  right_inv z := by simp

namespace Inject
variable {A : Type} {p : ℕ}

def addR (f : A → Word p) : A × Pair p ≃ A × Pair p :=
  addInto (fun x => (f x, 0))

def addS (g : A → Word p) : A × Pair p ≃ A × Pair p :=
  addInto (fun x => (0, g x))

def correction (f g : A → Word p) (o : Pair p) (x : A) :=
  χ (o.2 * f x) * χ (o.1 * g x)

@[simp] theorem norm_correction (f g : A → Word p) (o : Pair p) (x : A) :
    ‖correction f g o x‖ = 1 := by simp [correction]

variable [Fintype A] [DecidableEq A]

def beforeRead (f g : A → Word p) (v : Ket (Pair p)) : Op A (A × Pair p) :=
  perm (addS g) * (perm (addR f) * appendKet A v)

/-- All outcomes are retained, and the same circuit works for any input v. -/
def coupling (f g : A → Word p) (v : Ket (Pair p)) : Process A A :=
  ⟨Pair p, fun o => diagonal (correction f g o) *
    ((readRight A (Pair p)).K o * beforeRead f g v)⟩

theorem before_iso (f g : A → Word p) {v : Ket (Pair p)} (h : len v = 1) :
    IsIso (beforeRead f g v) :=
  (perm_iso _).mul ((perm_iso _).mul (append_iso h))

theorem coupling_tp (f g : A → Word p) {v : Ket (Pair p)} (h : len v = 1) :
    (coupling f g v).TP := by
  intro x
  change (∑ o : Pair p, len ((diagonal (correction f g o) *
    ((readRight A (Pair p)).K o * beforeRead f g v)) *ᵥ x)^2) = _
  have he (o : Pair p) (u : Ket A) : len (diagonal (correction f g o) *ᵥ u) = len u :=
    diagonal_iso (norm_correction _ _ _) u
  simp only [← mulVec_mulVec, he]
  exact (readRight_tp (A := A) (B := Pair p) (beforeRead f g v *ᵥ x)).trans
    (congrArg (· ^ 2) (before_iso f g h x))

theorem coupling_entry (f g : A → Word p) (v : Ket (Pair p)) (o : Pair p) (x y : A) :
    (coupling f g v).K o y x =
      correction f g o y * (if y = x then v (o.1 - f y, o.2 - g y) else 0) := by
  change (diagonal (correction f g o) *
    ((readRight A (Pair p)).K o * beforeRead f g v)) y x = _
  rw [diagonal_mul, readRight_mul, beforeRead, perm_mul, perm_mul]
  rcases o with ⟨r,s⟩
  simp [addR, addS, addInto, appendKet, Prod.mk_sub_mk]

theorem corrected_phase (r s u v : Word p) :
    χ (s*u) * χ (r*v) * χ ((r-u)*(s-v)) = χ (r*s) * χ (u*v) := by
  simp only [← χ_add]
  congr 1
  ring

theorem coupling_branch (f g : A → Word p) (o : Pair p) :
    (coupling f g (choi p)).K o = choi p o • diagonal (fun x => χ (f x * g x)) := by
  ext y x
  rw [coupling_entry, smul_apply, diagonal_apply]
  by_cases hh : y = x
  · subst x
    rcases o with ⟨r,s⟩
    simp only [ite_true, choi_apply, correction, smul_eq_mul]
    rw [mul_left_comm _ (invM p), corrected_phase, mul_assoc]
  · simp [hh]

theorem coupling_exact (f g : A → Word p) :
    (coupling f g (choi p)).Exact (diagonal (fun x => χ (f x * g x))) := by
  refine ⟨choi p, coupling_branch f g, ?_⟩
  change ∑ o : Pair p, ‖choi p o‖^2 = 1
  rw [← len_sq, choi_norm, one_pow]

theorem outcome_probability (f g : A → Word p) (o : Pair p) (x : Ket A) :
    len ((coupling f g (choi p)).K o *ᵥ x)^2 =
      (((2:ℝ)^p)⁻¹)^2 * len x^2 := by
  rw [coupling_branch, smul_mulVec, len_smul, mul_pow, choi, norm_labeled]
  rw [diagonal_iso (fun i => norm_χ (f i * g i))]

end Inject
end LinearQFT
