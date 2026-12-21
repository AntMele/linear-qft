import UnitaryQFT.Logic.Access

/-! Operate on a single entry of an array. This changes neither the auxiliary width nor the gate count. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B I : Type} [Reg A] [Reg B] [Fintype I] [DecidableEq I] {g : ℕ}

def reinsert (i : I) (J : Type) : J ⊕ ({j // j ≠ i} × J) ≃ I × J where
  toFun := Sum.elim (fun a => (i,a)) (fun z => (z.1.val,z.2))
  invFun z := if h : z.1 = i then .inl z.2 else .inr (⟨z.1,h⟩,z.2)
  left_inv := by
    rintro (a|⟨⟨j,h⟩,b⟩) <;> simp [*]
  right_inv := by
    rintro ⟨j,b⟩
    by_cases h : j = i <;> simp [h]

def slotW (i : I) : Pos ((A × B) × ({j // j ≠ i} → B)) ≃ Pos (A × (I → B)) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (reinsert i (Pos B)))

def slotD (i : I) : A × (I → B) ≃ (A × B) × ({j // j ≠ i} → B) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.funSplitAt i B)).trans (Equiv.prodAssoc _ _ _).symm

def slot (i : I) (c : Circuit (A × B)) : Circuit (A × (I → B)) :=
  view (left c ({j // j ≠ i} → B)) (slotW i)

variable {c : Circuit (A × B)}

theorem Size.slot (hc : Size c g) (i : I) : Size (Wired.slot i c) g :=
  (hc.left _).view _

theorem Has.slot [DecidableEq A] [DecidableEq B] {u : A → B → B}
    (hc : Has c (move fun z => (z.1,u z.1 z.2))) (i : I) :
    Has (Wired.slot i c)
      (move fun z => (z.1,Function.update z.2 i (u z.1 (z.2 i)))) := by
  refine ((hc.leftMove _).viewMove (slotD i) (slotW i) ?_).changeMove ?_
  · rintro z ((j|j)|j) <;> rfl
  · intro z
    apply (slotD i).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact Prod.ext rfl (Function.update_self i (u z.1 (z.2 i)) z.2).symm
    · ext ⟨j,h⟩
      exact (Function.update_of_ne h (u z.1 (z.2 i)) z.2).symm

end UnitaryQFT.Preprocessing.Wired
