import UnitaryQFT.Circuit.Plan
import LinearQFT.Circuit.Routing
import LinearQFT.Compiler.Basis

/-! Account for the final permutation only once. Gates 3 allows dyadic
phases of denominator at most 8. The last step expands these into T gates. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {g h a : ℕ} {U V : Sq A}

def Routed (U : Sq A) (g a : ℕ) : Prop :=
  ∃ e : A ≃ A, Wiring e ∧ Gates 3 (U.submatrix e id) g a

theorem routed (hu : Gates 3 U g a) : Routed U g a := ⟨_, Wiring.refl _, hu⟩

namespace Routed

theorem iso (hu : Routed U g a) : IsIso U := by
  obtain ⟨e,_,h⟩ := hu
  have hh := h.iso.coords e.symm (Equiv.refl A)
  simpa [submatrix_submatrix, Function.comp_def] using hh

theorem mono (hu : Routed U g a) (hle : g ≤ h) : Routed U h a := by
  obtain ⟨e,he,h⟩ := hu
  exact ⟨e,he,h.mono hle le_rfl⟩

theorem wire (hu : Routed U g a) {r c : B ≃ A} (hr : Wiring r) (hc : Wiring c) :
    Routed (U.submatrix r c) g a := by
  obtain ⟨e,he,h⟩ := hu
  refine ⟨_, (hc.trans he).trans hr.symm, (h.view hc).congr ?_⟩
  ext i j
  simp

theorem mul (hv : Routed V h a) (hu : Routed U g a) : Routed (V * U) (h+g) a := by
  obtain ⟨e,he,h₁⟩ := hu
  obtain ⟨f,hf,h₂⟩ := hv
  refine ⟨_,he.trans hf, (((h₂.view he).mul h₁).mono le_rfl (max_self _).le).congr ?_⟩
  exact submatrix_mul_equiv V U (e.trans f) e id

theorem left (hu : Routed U g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Routed (onLeft U B) g a := by
  obtain ⟨e,he,h⟩ := hu
  refine ⟨_,he.prod (Wiring.refl B), (h.left B).congr ?_⟩
  ext ⟨i,r⟩ ⟨j,s⟩
  simp [onLeft_apply]

theorem right (hu : Routed U g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Routed (onRight B U) g a :=
  (hu.left B).wire (Wiring.comm _ _) (Wiring.comm _ _)

theorem adjoint (hu : Routed U g a) : Routed Uᴴ g a := by
  obtain ⟨e,he,h⟩ := hu
  refine ⟨_,he.symm, (h.adjoint.view he.symm).congr ?_⟩
  ext i j
  simp [conjTranspose_apply]

theorem gates (hu : Routed U g a) : Gates 3 U (3 * width A + g) a := by
  obtain ⟨e,he,h⟩ := hu
  apply (((routing_cost he).mul h).mono le_rfl (by omega)).congr
  ext i j
  rw [perm_mul, submatrix_apply, Equiv.apply_symm_apply]
  rfl

theorem discrete (hu : Routed U g a) :
    Compiler.Discrete U (9 * (3 * width A + g)) := Compiler.of_gates hu.gates

end Routed

variable {E : Type} [Reg E] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem work_wiring {e : A ≃ B} (h : Wiring e) : Wiring (withWork E e) :=
  h.prod (Wiring.refl _)

theorem Plan.cost {P k : ℕ} {f : ∀ s : ℕ, Sq (Word s × E)} {W : Sq (A × E)}
    (plan : Plan P f U W k) (leaf : ∀ s, s ≤ P → Routed (f s) g a) :
    Routed W (k*g) a := by
  induction plan with
  | call s hs => simpa only [one_mul] using leaf s hs
  | backward s hs => simpa only [one_mul] using (leaf s hs).adjoint
  | seq _ _ h₁ h₂ =>
    rw [add_mul, Nat.add_comm]
    exact h₂.mul h₁
  | right B _ ih =>
    exact (ih.right B).wire (Wiring.assoc _ _ _) (Wiring.assoc _ _ _)
  | wire hr hc _ ih =>
    exact ih.wire (work_wiring hr) (work_wiring hc)

end UnitaryQFT
