import LinearQFT.Compiler.Primitive

/-! Changing wire order and acting on part of a larger input. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

theorem expand_branch {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] {M : Op (X × Z) (Y × Z)} {v w : Ket Z} {c : ℂ} {U : Op X Y}
    (h : M * appendKet X v = c • (appendKet Y w * U)) (y : Y) (z : Z) (x : X) :
    ∑ i, M (y,z) (x,i) * v i = c * (w z * U y x) := by
  rw [← apply_append,h,Matrix.smul_apply,smul_eq_mul,append_apply]

namespace Sim

theorem view {out : D ≃ B} {inp : C ≃ A} (h : Sim S F g r)
    (ho : Wiring out) (hi : Wiring inp) : Sim S (F.coords out inp) g r := by
  intro s t
  obtain ⟨a,ha⟩ := h s t
  let b : Refinement S (F.coords out inp) :=
    { J := a.J
      op := fun i j => (a.op i j).submatrix (out.prodCongr (Equiv.refl S.W))
        (inp.prodCongr (Equiv.refl S.W))
      coeff := a.coeff
      next := a.next
      left := a.left }
  refine ⟨b,ha.physical.view (ho.prod (Wiring.refl S.W)) (hi.prod (Wiring.refl S.W)),
    ha.budget,?_,ha.moment⟩
  intro i j hj
  ext ⟨y,z⟩ x
  rw [apply_append,Matrix.smul_apply,smul_eq_mul,append_apply]
  exact expand_branch (ha.exact i j hj) (out y) z (inp x)

def turn (X Y Z : Type) : (X × Y) × Z ≃ (X × Z) × Y :=
  ((Equiv.prodAssoc X Y Z).trans (Equiv.prodCongr (Equiv.refl X) (Equiv.prodComm _ _))).trans
    (Equiv.prodAssoc _ _ _).symm

theorem left (h : Sim S F g r) (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
    Sim S (F.withRef C) g r := by
  intro s t
  obtain ⟨a,ha⟩ := h s t
  let b : Refinement S (F.withRef C) :=
    { J := a.J
      op := fun i j => (onLeft (a.op i j) C).submatrix (turn B C S.W) (turn A C S.W)
      coeff := a.coeff
      next := a.next
      left := a.left }
  refine ⟨b,(ha.physical.left C).view (Wiring.swapLast B C S.W) (Wiring.swapLast A C S.W),
    ha.budget,?_,ha.moment⟩
  intro i j hj
  ext ⟨⟨y,c⟩,z⟩ ⟨x,d⟩
  rw [apply_append,Matrix.smul_apply,smul_eq_mul,append_apply]
  change ∑ k, onLeft (a.op i j) C ((y,z),c) ((x,k),d) * S.state s k =
    a.coeff i j * (S.state (a.next i j) z * onLeft (F.K i) C (y,c) (x,d))
  by_cases e : c = d
  · simpa only [onLeft_apply,if_pos e] using expand_branch (ha.exact i j hj) y z x
  · simp [onLeft_apply,e]

theorem right (h : Sim S F g r) (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
    Sim S (F.afterLeft C) g r :=
  (h.left C).view (Wiring.comm _ _) (Wiring.comm _ _)

end Sim

end LinearQFT.Compiler
