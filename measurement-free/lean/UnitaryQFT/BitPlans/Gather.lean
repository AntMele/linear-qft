import UnitaryQFT.BitPlans.Code

/-! Each entry is computed into its own output register. Its temporary values are uncomputed before proceeding to the next entry. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

@[inline] def write (c : Code f n) (e : Pos B ≃ Fin b) : Circuit (A × B) :=
  c.plan.act e (copy e (readsId B))

omit [Fintype A] [Fintype B] in
theorem write_size (c : Code f n) (e : Pos B ≃ Fin b) :
    Size (c.write e) (9*n+7*b) :=
  (c.cost.act (copy_size e (readsId B)) e).mono (by omega)

theorem write_has (c : Code f n) (e : Pos B ≃ Fin b) :
    Has (c.write e) (move fun z => (z.1,xorSubset univ z.2 (f z.1))) :=
  c.correct.act (u:=fun x y => xorSubset univ y x) ((reads_id B).copy e) e

omit [Reg A] [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B] in
theorem fill_array (v : I → A → B) (x : A) (y : I → B) (p : Fin k → I) (hp : Function.Injective p) :
    applyEach (fun l (z : A × (I → B)) =>
      (z.1,Function.update z.2 (p l) (xorSubset univ (z.2 (p l)) (v (p l) z.1)))) (x,y) =
      (x,fun j => if ∃ l, p l = j then xorSubset univ (y j) (v j x) else y j) := by
  induction k generalizing y with
  | zero => simp [applyEach]
  | succ k ih =>
    simp only [applyEach,List.finRange_succ,List.foldl_cons,List.foldl_map]
    have he := ih (Function.update y (p 0) (xorSubset univ (y (p 0)) (v (p 0) x)))
      (fun l => p l.succ) (hp.comp (Fin.succ_injective _))
    simp only [applyEach] at he
    rw [he]
    refine Prod.ext rfl ?_
    funext j
    dsimp only
    simp only [Fin.exists_fin_succ (P:=fun l => p l = j)]
    by_cases hj : j = p 0
    · subst j
      simp [hp.eq_iff]
    · simp [hj,Ne.symm hj]

@[inline] def gather (i : Index I) (e : Pos B ≃ Fin b) {v : I → A → B} (c : ∀ j, Code (v j) n) :
    Code (fun x j => v j x) (i.count*(9*n+7*b)) := by
  let t (j : Fin i.count) := slot (i.name j) ((c (i.name j)).write e)
  have ht (j : Fin i.count) : Size (t j) (9*n+7*b) :=
    ((c (i.name j)).write_size e).slot _
  refine ⟨Plan.clean (pool (9*n+7*b) _ t (fun j => (ht j).space)),?_,
    Plan.clean_cost (pool_size _ ht le_rfl)⟩
  apply Plan.clean_has (pool_move _ (fun j => Has.slot
    (u:=fun a w => xorSubset univ w (v (i.name j) a)) ((c (i.name j)).write_has e) (i.name j)))
  intro x
  rw [fill_array v x _ i.name i.name.injective]
  refine Prod.ext rfl ?_
  funext j
  dsimp only
  rw [if_pos (i.name.surjective j)]
  exact xorSubset_zero _

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
