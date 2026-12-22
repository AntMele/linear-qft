import HexagonV2.Twice.Pass

/-!
# Extracting a phase from a label

Subtracting y multiplies the component on the proposed label x by
the desired phase. Uncomputing the preparation contributes the squared
overlap with that label and zero workspace.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

def amplitudes (F : Sq A) (b : B) (V : Sq (A × B)) : Op (A × B) A :=
  (init A b * F)ᴴ * V

theorem amplitudes_entry (F : Sq A) (b : B) (V : Sq (A × B)) (z : A) (i : A × B) :
    amplitudes F b V z i = ∑ u, conj (F u z) * V (u,b) i := by
  simp [amplitudes,Matrix.mul_apply,init,appendKet,Fintype.sum_prod_type,ite_mul,
    apply_ite (starRingEnd ℂ)]

theorem amplitudes_coordinate (F : Sq A) (b : B) (V : Sq (A × B)) (z : A) (i : A × B) :
    amplitudes F b V z i = coordinates F V (z,b) i := by
  rw [amplitudes_entry,coordinates,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [onLeft_apply,apply_ite (starRingEnd ℂ),ite_mul]

theorem eigen {F S : Sq A} (hF : IsIso F) {d : A → ℂ} (h : S * F = F * diagonal d)
    (b : B) : (init A b * F)ᴴ * onLeft S B = diagonal d * (init A b * F)ᴴ := by
  have he : Fᴴ * S = diagonal d * Fᴴ := by
    calc
      _ = Fᴴ * S * F * Fᴴ := by rw [Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hF.gram,Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_assoc Fᴴ,h,← Matrix.mul_assoc Fᴴ,hF.gram,Matrix.one_mul]
  have hi := init_onLeft Sᴴ b
  rw [conjTranspose_conjTranspose] at hi
  rw [conjTranspose_mul,Matrix.mul_assoc,hi,← Matrix.mul_assoc,he,Matrix.mul_assoc]

theorem signal {F S : Sq A} (hF : IsIso F) {d : A → ℂ} (h : S * F = F * diagonal d)
    (b : B) (V : Sq (A × B)) (x : A) (i : A × B) :
    idealPass F b V S x i i = d x * ↑(‖amplitudes F b V x i‖^2) := by
  let L := amplitudes F b V
  have hr : idealPass F b V S x = Lᴴ * diagonal (basis x) * (diagonal d * L) := by
    have hh : diagonal d * L = (init A b * F)ᴴ * (onLeft S B * V) := by
      rw [← Matrix.mul_assoc,eigen hF h,Matrix.mul_assoc]; rfl
    rw [hh]
    simp only [L,amplitudes,idealPass,projector,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hr,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,conjTranspose_apply,Complex.star_def]
  simp [basis,Pi.single_apply,L,mul_ite,ite_mul,← Complex.conj_mul']
  ring

theorem pass_signal {F S : Sq A} (hF : IsIso F) {d : A → ℂ} (hs : IsIso S)
    (h : S * F = F * diagonal d) {T : Test A W} (ht : T.sound F η) (b : B)
    {V : Sq (A × B)} (hv : IsIso V) (x : A) (i : A × B) :
    let z := (i,T.start,false)
    ‖pass T b V S x z z - d x * ↑(‖amplitudes F b V x i‖^2)‖ ≤ η := by
  rw [← signal hF h]
  exact pass_entry ht hv hs b x i

end HexagonV2.Twice
