import HexagonV2.Twice.Pass

/-!
# Substituting approximate unitaries

The extra register W is initialized once. Consecutive calls reuse the
same register, without requiring the actual intermediate state to have
returned it to its initial value.
-/

noncomputable section
namespace HexagonV2.Simulation
open HexagonV2.Twice HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

structure Sim (w : W) (U : Sq (A × W)) (F : Sq A) (d : ℝ) : Prop where
  actual : IsIso U
  ideal : IsIso F
  nonneg : 0 ≤ d
  error : Near (U * init A w) (init A w * F) d

variable {w : W} {U V : Sq (A × W)} {F G : Sq A} {d e : ℝ}

theorem perfect (w : W) (h : IsIso F) : Sim w (onLeft F W) F 0 := by
  refine ⟨h.onLeft _,h,le_rfl,?_⟩
  rw [extend_init]
  intro x; simp [len]

theorem Sim.combine (h : Sim w U F d) (k : Sim w V G e) :
    Sim w (V * U) (G * F) (d+e) :=
  ⟨k.actual.mul h.actual,k.ideal.mul h.ideal,add_nonneg h.nonneg k.nonneg,
    joint_step k.actual h.ideal h.error k.error⟩

theorem Sim.after (h : Sim w U F d) (hg : IsIso G) :
    Sim w (onLeft G W * U) (G * F) d := by
  simpa only [add_zero] using h.combine (perfect w hg)

theorem Sim.before (h : Sim w U F d) (hg : IsIso G) :
    Sim w (U * onLeft G W) (F * G) d := by
  simpa only [zero_add] using (perfect w hg).combine h

theorem Sim.adjoint (h : Sim w U F d) :
    Sim w Uᴴ Fᴴ d :=
  ⟨adj_iso h.actual,adj_iso h.ideal,h.nonneg,joint_inverse h.actual h.ideal h.error⟩

def view (e : B ≃ A) (U : Sq (A × W)) : Sq (B × W) :=
  U.submatrix (withWork W e) (withWork W e)

theorem Sim.reorder (h : Sim w U F d) (r : B ≃ A) :
    Sim w (view r U) (Twice.reorder r F) d := by
  rw [show Twice.reorder r F = F.submatrix r r by ext; rw [reorder_entry]; rfl]
  exact ⟨h.actual.coords _ _,h.ideal.coords _ _,h.nonneg,joint_wire _ _ h.error⟩

def extend (B : Type) [DecidableEq B] (U : Sq (A × W)) : Sq ((B × A) × W) :=
  (onRight B U).submatrix (Equiv.prodAssoc B A W) (Equiv.prodAssoc B A W)

theorem Sim.right (h : Sim w U F d) (B : Type) [Fintype B] [DecidableEq B] :
    Sim w (extend B U) (onRight B F) d :=
  ⟨(h.actual.onRight _).coords _ _,h.ideal.onRight _,h.nonneg,joint_right B h.nonneg h.error⟩

def extendLeft (B : Type) [DecidableEq B] (U : Sq (A × W)) :=
  view (Equiv.prodComm A B) (extend B U)

theorem Sim.left (h : Sim w U F d) (B : Type) [Fintype B] [DecidableEq B] :
    Sim w (extendLeft B U) (onLeft F B) d := by
  have he : Twice.reorder (Equiv.prodComm A B) (onRight B F) = onLeft F B := by
    ext ⟨x,b⟩ ⟨y,c⟩
    rw [reorder_entry]
    exact (onRight_apply F b c x y).trans (onLeft_apply F x y b c).symm
  rw [← he]; exact (h.right B).reorder _

end HexagonV2.Simulation
