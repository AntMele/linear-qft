import UnitaryQFT.Wired.Sequential

/-! Only a permutation of wire positions is free. The matrix equality is checked on every assignment to the other registers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B D : Type} [Reg A] [Reg B] [Reg D] {n a g : ℕ} {c : Circuit A} {U : Sq A}

def view (c : Circuit A) (r : Pos A ≃ Pos B) : Circuit B :=
  ⟨c.aux,fun p => c.emit (p.rename r)⟩

theorem Size.view (h : Size c g) (r : Pos A ≃ Pos B) : Size (Wired.view c r) g :=
  ⟨h.space,fun p => h.length (p.rename r)⟩

theorem Has.view (h : Has c U) (e : B ≃ A) (r : Pos A ≃ Pos B)
    (hr : ∀ x i, atBit (e x) i = atBit x (r i)) :
    Has (Wired.view c r) (U.submatrix e e) := by
  constructor
  · intro n p x hx i j
    have hh := h.entry _ _ (hx.rename e r hr) (e i) (e j)
    simpa only [Wired.view,Equiv.symm_apply_apply,submatrix_apply] using hh
  · intro n p
    exact (h.keeps (p.rename r)).change (q:=p) fun _ hk =>
      ⟨fun i => hk.1 (r i),hk.2⟩

def left (c : Circuit A) (B : Type) [Reg B] : Circuit (A × B) :=
  ⟨c.aux,fun p => c.emit p.left⟩

theorem Size.left (h : Size c g) (B : Type) [Reg B] : Size (Wired.left c B) g :=
  ⟨h.space,fun p => h.length p.left⟩

theorem Has.left (h : Has c U) (B : Type) [Reg B] [DecidableEq B] :
    Has (Wired.left c B) (onLeft U B) := by
  constructor
  · rintro n p x hx ⟨i,u⟩ ⟨j,v⟩
    rw [onLeft_apply]
    by_cases he : u = v
    · subst v
      rw [if_pos rfl]
      exact h.entry _ _ (hx.left u) i j
    rw [if_neg he]
    by_contra hn
    apply he
    apply bit_ext
    intro k
    change atBit (i,u) (Sum.inr k) = atBit (j,v) (Sum.inr k)
    rw [←hx.read,←hx.read]
    apply h.keeps p.left _ _ hn
    exact ⟨(fun _ hu => by cases p.one hu),fun v => (p.sep _ v).symm⟩
  · intro n p
    exact (h.keeps p.left).change (q:=p) fun _ hk =>
      ⟨fun i => hk.1 (.inl i),hk.2⟩

def right (c : Circuit A) (B : Type) [Reg B] : Circuit (B × A) :=
  view (left c B) (Equiv.sumComm (Pos A) (Pos B))

theorem Size.right (h : Size c g) (B : Type) [Reg B] : Size (Wired.right c B) g :=
  (h.left B).view _

theorem Has.right (h : Has c U) (B : Type) [Reg B] [DecidableEq B] :
    Has (Wired.right c B) (onRight B U) := by
  have he : (onLeft U B).submatrix (Equiv.prodComm B A) (Equiv.prodComm B A) = onRight B U := by
    ext ⟨u,i⟩ ⟨v,j⟩
    simp [onRight_apply,onLeft_apply]
  rw [←he]
  exact (h.left B).view (Equiv.prodComm B A) (Equiv.sumComm (Pos A) (Pos B)) (by rintro x (i|i) <;> rfl)

end UnitaryQFT.Preprocessing.Wired
