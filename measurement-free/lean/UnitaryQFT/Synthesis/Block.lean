import UnitaryQFT.Circuit.Amplify

/-! Composition of finite circuits with a specified block on zero work bits.
The persistent ancillas of consecutive blocks are disjoint. Only the clean
scratch is reused, so no projection is inserted between the two circuits. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A]
  [Reg B] [Fintype B] [DecidableEq B] {g h a : ℕ} {X Y : Sq A}

theorem word_wiring (D : Type) [Reg D] :
    ∃ e : Word (width D) ≃ D, Wiring e ∧ e 0 = zeros D := by
  let p : Pos (Word (width D)) ≃ Pos D := Fintype.equivOfCardEq (width_word (width D))
  let e : Word (width D) ≃ D :=
    (Reg.enc.trans (Equiv.arrowCongr p (Equiv.refl Bool))).trans Reg.enc.symm
  have he (j : Pos D) (x : Word (width D)) : atBit (e x) j = atBit x (p.symm j) := by
    simp [e, atBit]
  refine ⟨e,fun j => ⟨p.symm j, he j⟩,bit_ext fun j => ?_⟩
  rw [he, ← zeros_word]
  simp [zeros, atBit]

def Compiles (X : Sq A) (g : ℕ) : Prop :=
  ∃ w ≤ g, ∃ U : Sq (A × Word w), Gates 3 U g g ∧ zeroBlock (init A 0) U = X

namespace Compiles

theorem of_aux {c : ℕ} {U : Sq (A × B)} (hu : Gates 3 U g a)
    (hw : width B ≤ c) (hg : g ≤ c) (ha : a ≤ c)
    (he : ∀ i j, U (i,zeros B) (j,zeros B) = X i j) : Compiles X c := by
  obtain ⟨e,hwe,he0⟩ := word_wiring B
  refine ⟨_,hw,_,(hu.view ((Wiring.refl A).prod hwe)).mono hg ha,?_⟩
  ext i j
  rw [read_block]
  change U (i,e 0) (j,e 0) = _
  rw [he0, he]

theorem of_gate (hu : Gates 3 X g a) : Compiles X (max g a) := by
  apply of_aux (hu.left (Word 0)) (by simp [width_word]) (le_max_left _ _) (le_max_right _ _)
  simp [onLeft_apply]

theorem contract (hx : Compiles X g) : ‖X‖ ≤ 1 := by
  obtain ⟨w,_,_,hu,rfl⟩ := hx
  exact zeroBlock_contract (init_iso _) hu.iso

theorem mono (hx : Compiles X g) (hg : g ≤ h) : Compiles X h := by
  obtain ⟨w,hw,U,hu,hx⟩ := hx
  exact ⟨w,hw.trans hg,U,hu.mono hg hg,hx⟩

theorem view (hx : Compiles X g) {e : B ≃ A} (he : Wiring e) :
    Compiles (X.submatrix e e) g := by
  obtain ⟨w,hw,U,hu,rfl⟩ := hx
  refine ⟨w,hw,_,hu.view (he.prod (Wiring.refl _)),?_⟩
  ext i j
  rw [read_block, submatrix_apply, submatrix_apply, read_block]
  rfl

theorem adjoint (hx : Compiles X g) : Compiles Xᴴ g := by
  obtain ⟨w,hw,U,hu,rfl⟩ := hx
  refine ⟨w,hw,_,hu.adjoint,?_⟩
  ext i j
  rw [read_block, conjTranspose_apply, conjTranspose_apply, read_block]

theorem left (hx : Compiles X g) (D : Type) [Reg D] [Fintype D] [DecidableEq D] :
    Compiles (onLeft X D) g := by
  obtain ⟨w,hw,U,hu,rfl⟩ := hx
  refine ⟨w,hw,_,(hu.left D).view (Wiring.swapLast A D (Word w)),?_⟩
  ext ⟨i,s⟩ ⟨j,t⟩
  rw [read_block]
  change onLeft U D ((i,0),s) ((j,0),t) = _
  simp only [onLeft_apply,read_block]

theorem hide {X : Sq (A × B)} (hx : Compiles X g) :
    Compiles (zeroBlock (init A (zeros B)) X) (g + width B) := by
  obtain ⟨w,hw,U,hu,rfl⟩ := hx
  apply of_aux (hu.view (Wiring.assoc A B (Word w)).symm)
    (by rw [width_prod, width_word]; omega) (by omega) (by omega)
  intro i j
  rw [zeros_prod, zeros_word, read_block, read_block]
  rfl

theorem mul (hx : Compiles X g) (hy : Compiles Y h) : Compiles (X * Y) (g+h) := by
  obtain ⟨w,hw,U,hu,rfl⟩ := hx
  obtain ⟨v,hv,V,hv',rfl⟩ := hy
  have h₁ := (hu.left (Word v)).view (Wiring.assoc A (Word w) (Word v)).symm
  have h₂ := (hv'.left (Word w)).view (((Wiring.refl A).prod (Wiring.comm (Word w) (Word v))).trans
    (Wiring.assoc A (Word v) (Word w)).symm)
  apply of_aux (h₁.mul h₂) (by simp only [width_prod,width_word]; omega) le_rfl (by omega)
  intro i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onLeft_apply, ite_mul, mul_ite, read_block,
    zeros_prod, zeros_word]

end Compiles
end UnitaryQFT
