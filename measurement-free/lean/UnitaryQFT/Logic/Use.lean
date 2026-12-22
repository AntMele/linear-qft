import UnitaryQFT.Logic.Combine
import UnitaryQFT.Logic.Access

/-! Use the result of a computation as the control of a reversible operation on a separate register, then uncompute the result and all intermediate values. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Plan

section

variable {A B R D : Type} [Reg A] [Reg B] [Reg R] [Reg D]

@[inline] def sourceW : Pos (((A × B) × R) × D) ≃ Pos ((A × D) × (B × R)) where
  toFun := Sum.elim (Sum.elim (Sum.elim (fun i => (.inl (.inl i))) (fun i => (.inr (.inl i)))) (fun i => (.inr (.inr i)))) (fun i => (.inl (.inr i)))
  invFun := Sum.elim (Sum.elim (fun i => (.inl (.inl (.inl i)))) (fun i => (.inr i))) (Sum.elim (fun i => (.inl (.inl (.inr i)))) (fun i => (.inl (.inr i))))
  left_inv := by rintro (((i|i)|i)|i) <;> rfl
  right_inv := by rintro ((i|i)|(i|i)) <;> rfl

def source : ((A × D) × (B × R)) ≃ (((A × B) × R) × D) where
  toFun z := (((z.1.1,z.2.1),z.2.2),z.1.2)
  invFun z := ((z.1.1.1,z.2),(z.1.1.2,z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem source_read (x : ((A × D) × (B × R))) (i : Pos (((A × B) × R) × D)) :
    atBit (source x) i = atBit x (sourceW i) := by
  rcases i with (((i|i)|i)|i) <;> rfl

end

section

variable {B D A R : Type} [Reg B] [Reg D] [Reg A] [Reg R]

@[inline] def targetW : Pos ((B × D) × (A × R)) ≃ Pos ((A × D) × (B × R)) where
  toFun := Sum.elim (Sum.elim (fun i => (.inr (.inl i))) (fun i => (.inl (.inr i)))) (Sum.elim (fun i => (.inl (.inl i))) (fun i => (.inr (.inr i))))
  invFun := Sum.elim (Sum.elim (fun i => (.inr (.inl i))) (fun i => (.inl (.inr i)))) (Sum.elim (fun i => (.inl (.inl i))) (fun i => (.inr (.inr i))))
  left_inv := by rintro ((i|i)|(i|i)) <;> rfl
  right_inv := by rintro ((i|i)|(i|i)) <;> rfl

def target : ((A × D) × (B × R)) ≃ ((B × D) × (A × R)) where
  toFun z := ((z.2.1,z.1.2),(z.1.1,z.2.2))
  invFun z := ((z.2.1,z.1.2),(z.1.1,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem target_read (x : ((A × D) × (B × R))) (i : Pos ((B × D) × (A × R))) :
    atBit (target x) i = atBit x (targetW i) := by
  rcases i with ((i|i)|(i|i)) <;> rfl

end

set_option synthInstance.maxSize 2048

variable {A B D : Type} [Reg A] [Reg B] [Reg D] {b g h : ℕ}
  {p : Plan A B} {c : Circuit (B × D)}

def act (e : Pos B ≃ Fin b) (p : Plan A B) (c : Circuit (B × D)) : Circuit (A × D) :=
  hide (joinOrder e (wordOrder p.extra))
    (around (view (left p.code D) sourceW) (view (left c (A × Word p.extra)) targetW))

theorem Cost.act (hp : p.Cost g) (hc : Size c h) (e : Pos B ≃ Fin b) :
    Size (p.act e c) (9*g+h+b) := by
  apply ((around_size ((hp.gates.left D).view sourceW)
    ((hc.left (A × Word p.extra)).view targetW)).hide (joinOrder e (wordOrder p.extra))).mono
  have := hp.space
  omega

variable [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] {f : A → B} {u : B → D → D}

theorem Computes.act (hp : p.Computes f)
    (hc : Has c (move (fun z => (z.1,u z.1 z.2)))) (e : Pos B ≃ Fin b) :
    Has (p.act e c) (move (fun z => (z.1,u (f z.1) z.2))) := by
  obtain ⟨F,hF,h⟩ := hp
  have h₁ := (hF.leftMove D).viewMove source sourceW source_read
  have h₂ := (hc.leftMove (A × Word p.extra)).viewMove target targetW target_read
  have hw := (around_has h₁ h₂).hide (joinOrder e (wordOrder p.extra))
  convert hw using 1
  ext ⟨a,d⟩ ⟨a',d'⟩
  simp only [submatrix_apply,source,target,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,
    zeros_prod,h,move]
  by_cases ha : a = a'
  · subst a'
    simp
  · simp [ha]

end Plan

end UnitaryQFT.Preprocessing.Wired
