import UnitaryQFT.Wired.Hide

/-! Relocate an entire gate list into a caller's layout. The transition amplitudes on initialized wires agree with those of the source list. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A : Type} [Reg A] {n a N : ℕ}

def embed (e : Pos A ≃ Fin n) (p : Place A N a) : Fin (n+a) ↪ Fin N where
  toFun i := Sum.elim (fun j => p.data (e.symm j)) p.aux (finSumFinEquiv.symm i)
  inj' := by
    intro i j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply]
    cases i <;> cases j <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · exact fun h => congrArg _ (congrArg Sum.inl (e.symm.injective (p.one h)))
    · exact fun h => False.elim (p.sep _ _ h)
    · exact fun h => False.elim (p.sep _ _ h.symm)
    · exact fun h => congrArg _ (congrArg Sum.inr (p.aux.injective h))

theorem outside_embed (e : Pos A ≃ Fin n) (p : Place A N a) (k : Fin N) (hk : Outside p k)
    (i : Fin (n+a)) : embed e p i ≠ k := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp only [embed, Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  · exact hk.1 _
  · exact hk.2 _

theorem relocated_keeps (e : Pos A ≃ Fin n) (p : Place A N a) (l : List (Gate (n+a))) :
    Keeps p (run (l.map (Gate.relocate (embed e p)))) := by
  induction l with
  | nil => exact Keeps.one p
  | cons g gs ih =>
    rw [List.map_cons, run]
    refine ih.mul ?_
    intro x y he k hk
    have hh := outside_embed e p k hk
    cases g with
    | H i =>
      simp only [Gate.relocate,Gate.matrix,of_apply] at he
      split at he
      next h => rw [h,Function.update_of_ne (hh i).symm]
      contradiction
    | T i =>
      by_cases h : x = y
      · rw [h]
      · exact False.elim (he (diagonal_apply_ne _ h))
    | CNOT i j hij =>
      simp only [Gate.relocate,Gate.matrix,of_apply] at he
      split at he
      next h => rw [h,Function.update_of_ne (hh j).symm]
      contradiction

open scoped Classical in
noncomputable def surround (e : Fin n ↪ Fin N) (z : State N) (y : State n) (k : Fin N) :=
  if h : ∃ i, e i = k then y h.choose else z k

theorem surround_on (e : Fin n ↪ Fin N) (z : State N) : OnWires e (surround e z) := by
  constructor
  · intro y i
    have he : ∃ j, e j = e i := ⟨i,rfl⟩
    rw [surround,dif_pos he,e.injective he.choose_spec]
  · intro x y i h
    rw [surround,surround,dif_neg (not_exists.mpr h),dif_neg (not_exists.mpr h)]

theorem surround_config (e : Pos A ≃ Fin n) (p : Place A N a) {x : A → State N}
    (hx : Holds p x) (y : A) :
    surround (embed e p) (x (zeros A)) (config e a y) = x y := by
  funext k
  by_cases hk : ∃ i, embed e p i = k
  · obtain ⟨i,rfl⟩ := hk
    rw [(surround_on _ _).read]
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp only [embed,Function.Embedding.coeFn_mk,config,Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, hx.read,hx.clean]
  · rw [surround,dif_neg hk]
    apply hx.extra
    intro i hi
    apply hk
    exact ⟨finSumFinEquiv (.inl (e i)),by simp [embed,hi]⟩

def literal (e : Pos A ≃ Fin n) (l : List (Gate (n+a))) : Circuit A :=
  ⟨a,fun p => l.map (Gate.relocate (embed e p))⟩

theorem literal_has (e : Pos A ≃ Fin n) (l : List (Gate (n+a))) :
    Has (literal e l) ((run l).submatrix (config e a) (config e a)) := by
  refine ⟨?_,fun p => relocated_keeps e p l⟩
  intro N p x hx i j
  change Place A N a at p
  let f := surround (embed e p) (x (zeros A))
  have hf : OnWires (embed e p) f := surround_on _ _
  have fm : Function.Injective f := by
    intro a b h
    ext k
    rw [←hf.read a k,←hf.read b k,h]
  have he := congrArg (fun M => M (f (config e a i)) (config e a j)) (hf.list l)
  have he' : ∀ i j, (move f * run l) (f i) j = run l i j := by
    intro u v
    simp [Matrix.mul_apply,move,fm.eq_iff,ite_mul]
  dsimp only at he
  rw [move_col,he'] at he
  unfold f at he
  rw [surround_config e p hx,surround_config e p hx] at he
  exact he

theorem literal_size (e : Pos A ≃ Fin n) (l : List (Gate (n+a))) :
    Size (literal e l) (a+l.length) :=
  ⟨Nat.le_add_right _ _,fun p => by simp [literal]⟩

end UnitaryQFT.Preprocessing.Wired
