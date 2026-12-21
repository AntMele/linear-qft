import UnitaryQFT.Wired.Conditional

/-! Rules for reversible maps on words. These are identities of matrices, so they also hold on inputs entangled with the rest of the circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B : Type} [Reg A] [Reg B] [DecidableEq A] [DecidableEq B]
  {c t : Circuit A} {f g : A → A} {n a : ℕ}

theorem Has.thenMove [Fintype A] (hc : Has c (move f)) (ht : Has t (move g)) :
    Has (Wired.seq c t) (move (fun x => g (f x))) := by
  rw [← move_mul]
  exact hc.seq ht

theorem Has.leftMove (hc : Has c (move f)) (B : Type) [Reg B] [DecidableEq B] :
    Has (Wired.left c B) (move fun z => (f z.1,z.2)) := by
  rw [← move_left]
  exact hc.left _

theorem Has.rightMove (hc : Has c (move f)) (B : Type) [Reg B] [DecidableEq B] :
    Has (Wired.right c B) (move fun z => (z.1,f z.2)) := by
  rw [← move_right]
  exact hc.right _

theorem Has.viewMove (hc : Has c (move f)) (e : B ≃ A) (r : Pos A ≃ Pos B)
    (hr : ∀ x i, atBit (e x) i = atBit x (r i)) :
    Has (Wired.view c r) (move fun z => e.symm (f (e z))) := by
  rw [← move_view]
  exact hc.view e r hr

theorem Has.hideMove {u : Circuit (A × B)} {F : A × B → A × B} (hc : Has u (move F))
    (e : Pos B ≃ Fin n) (h : ∀ x, F (x,zeros B) = (f x,zeros B)) :
    Has (Wired.hide e u) (move f) := by
  have he := hc.hide e
  convert he using 1
  ext i j
  simp [move,h]

theorem Has.inverseMove (hc : Has c (move f)) (h : ∀ i j, j = f i ↔ i = g j) :
    Has (Wired.adj c) (move g) := by
  convert hc.adj using 1
  ext i j
  simp [move,h]

theorem Has.changeMove (hc : Has c (move f)) (h : ∀ x, f x = g x) :
    Has c (move g) := funext h ▸ hc

theorem empty_move (A : Type) [Reg A] [DecidableEq A] : Has (empty A) (move id) := by
  exact empty_has A

omit [DecidableEq A] in
theorem Holds.update {p : Place A n a} {x : A → State n} (hx : Holds p x)
    (i j : A) (l : Pos A) (v : Bool) (hv : atBit i l = v)
    (h : ∀ k, k ≠ l → atBit i k = atBit j k) :
    x i = Function.update (x j) (p.data l) v := by
  funext k
  by_cases hy : ∃ t, p.data t = k
  · obtain ⟨t,rfl⟩ := hy
    by_cases ht : t = l
    · subst t
      rw [Function.update_self,hx.read,hv]
    · rw [Function.update_of_ne (p.one.ne ht),hx.read,hx.read,h t ht]
  · have hh := not_exists.mp hy
    rw [Function.update_of_ne (Ne.symm (hh l)),hx.extra _ _ _ hh]

end UnitaryQFT.Preprocessing.Wired
