import HexagonV2.Physical.Rows

/-!
# Reversible register operations with physical gate lists
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}
structure Moves (f : A → A) (g d : ℕ) : Prop where
  builds : Builds (move f) g d
  inj : Function.Injective f

namespace Moves
variable {f r : A → A}

theorem atom (h : Reversible 3 f g a) : Moves f (9*g+a) (9*g) := by
  refine ⟨atoms h.gate,?_⟩
  intro x y he
  have hh := h.gate.iso.gram
  have H := congrArg (fun M => M x x) hh
  have K := congrArg (fun M => M x y) hh
  change ((move f)ᴴ * move f) x x = (1 : Sq A) x x at H
  change ((move f)ᴴ * move f) x y = (1 : Sq A) x y at K
  by_contra hn
  rw [move_col,he] at H
  rw [move_col] at K
  simpa [Matrix.one_apply,hn] using H.symm.trans K

theorem same (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Moves (fun x : A => x) 0 0 := atom Reversible.skip

omit [Fintype A] in
theorem change (h : Moves f g d) (he : ∀ x, f x = r x) :
    Moves r g d := (funext he : f = r) ▸ h

omit [Fintype A] in
theorem mono (h : Moves f g d) (hg : g ≤ a) (hd : d ≤ b) :
    Moves f a b := ⟨h.builds.mono hg hd,h.inj⟩

theorem seq (hf : Moves f g d) (hr : Moves r h t) :
    Moves (fun z => r (f z)) (g+h) (d+t) := by
  refine ⟨?_, hr.inj.comp hf.inj⟩
  rw [← move_mul]
  exact hf.builds.seq hr.builds

omit [Fintype A] in
theorem left (hf : Moves f g d) (B : Type) [Reg B] [DecidableEq B] :
    Moves (fun z : A × B => (f z.1,z.2)) g d := by
  refine ⟨?_,fun _ _ h => Prod.ext (hf.inj (congrArg Prod.fst h)) (Prod.mk.inj h).2⟩
  rw [← move_left]
  exact hf.builds.left B

omit [Fintype A] in
theorem right (hf : Moves f g d) (B : Type) [Reg B] [DecidableEq B] :
    Moves (fun z : B × A => (z.1,f z.2)) g d := by
  refine ⟨?_,fun _ _ h => Prod.ext (Prod.mk.inj h).1 (hf.inj (congrArg Prod.snd h))⟩
  rw [← move_right]
  exact hf.builds.right B

omit [Fintype A] [Fintype B] in
theorem view (hf : Moves f g d) {e : B ≃ A} (he : Wiring e) :
    Moves (fun z => e.symm (f (e z))) g d := by
  refine ⟨?_,e.symm.injective.comp (hf.inj.comp e.injective)⟩
  rw [← move_view]
  exact hf.builds.view he

theorem inverse (hf : Moves f g d) :
    ∃ r : A → A, Moves r (7*g) (7*d) ∧ ∀ x, r (f x) = x := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf.inj)
  refine ⟨e.symm,⟨?_,e.symm.injective⟩,e.symm_apply_apply⟩
  have eq : move e.symm = (move e)ᴴ := by
    ext x y
    simp [move,Equiv.eq_symm_apply,eq_comm]
  rw [eq]
  exact hf.builds.adjoint

theorem clean {F : A × B → A × B} (h : Moves F g d)
    (he : ∀ x, F (x,zeros B) = (f x,zeros B)) :
    Moves f (g + width B) d := by
  refine ⟨h.builds.clean ?_,?_⟩
  · rw [zero_move,move_mul,move_mul]
    exact congrArg move (funext he)
  · intro x y heq
    have hh := h.inj ((he x).trans (by rw [heq,he y]))
    exact congrArg Prod.fst hh

theorem tensor {k : B → B} (hf : Moves f g d) (hk : Moves k h d) :
    Moves (fun z : A × B => (f z.1,k z.2)) (g+h) d := by
  refine ⟨?_,fun _ _ eq => Prod.ext (hf.inj (congrArg Prod.fst eq)) (hk.inj (congrArg Prod.snd eq))⟩
  convert hf.builds.tensor hk.builds using 1
  ext ⟨x,y⟩ ⟨i,j⟩
  simp [move, Matrix.kroneckerMap_apply,ite_and]
  split_ifs <;> rfl

theorem rows {I : Type} [Fintype I] [DecidableEq I] {F : I → A → A}
    (h : ∀ i, Moves (F i) g d) :
    Moves (fun x : I → A => fun i => F i (x i)) (Fintype.card I*g) d := by
  refine ⟨?_,fun _ _ he => funext (fun i => (h i).inj (congrFun he i))⟩
  convert Builds.rows _ (fun i => (h i).builds) using 1
  ext x y
  by_cases he : x = fun i => F i (y i)
  · subst x
    simp [LinearQFT.parallel,move]
  · have hh : ∃ i, x i ≠ F i (y i) := by
      by_contra! hh
      exact he (funext hh)
    obtain ⟨i,hi⟩ := hh
    simp only [move,Matrix.of_apply,if_neg he,LinearQFT.parallel]
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

end Moves
end HexagonV2.Physical
