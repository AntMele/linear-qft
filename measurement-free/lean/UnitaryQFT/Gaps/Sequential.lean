import UnitaryQFT.Gaps.Masks

/-! Fill an array in order using the input and the preceding entries. Each update uses fresh space for just one output word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gaps

open BitPlans BitPlans.Code Compact Sampling
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


abbrev Outside (m : ℕ) (i : Fin m) (B : Type) := {j // j ≠ i} → B

variable [Reg A] [Reg B] [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

def expose (i : Fin m) : A × (Fin m → B) ≃ (A × Outside m i B) × B :=
  (slotD i).trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))

def exposeW (i : Fin m) : Pos ((A × Outside m i B) × B) ≃ Pos (A × (Fin m → B)) :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (slotW i)))

def rest (i : Fin m) (z : A × (Fin m → B)) : A × Outside m i B :=
  (z.1,fun j => z.2 j.1)

def change (i : Fin m) (v : A × Outside m i B → B) (z : A × (Fin m → B)) :=
  (z.1,Function.update z.2 i (xorSubset univ (z.2 i) (v (rest i z))))

@[inline] def fill (i : Fin m) {v : A × Outside m i B → B} (c : Code v n)
    (e : Pos B ≃ Fin b) : Circuit (A × (Fin m → B)) :=
  view (c.write e) (exposeW i)

theorem fill_has (i : Fin m) {v : A × Outside m i B → B} (c : Code v n)
    (e : Pos B ≃ Fin b) : Has (fill i c e) (move (change i v)) := by
  refine ((c.write_has e).viewMove (expose i) (exposeW i) ?_).changeMove ?_
  · rintro z ((j|j)|j) <;> rfl
  · intro z
    apply (expose i).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · refine Prod.ext rfl ?_
      funext j
      exact (Function.update_of_ne j.property (xorSubset univ (z.2 i) (v (rest i z))) z.2).symm
    · exact (Function.update_self i (xorSubset univ (z.2 i) (v (rest i z))) z.2).symm

def Causal (v : ∀ i : Fin m, A × Outside m i B → B) (u : A → Fin m → B) :=
  ∀ (i : Fin m) (x : A) (y : Outside m i B),
    (∀ j, j.val < i → y j = u x j.val) → v i (x,y) = u x i

omit [Reg A] [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem advance {v : ∀ i : Fin m, A × Outside m i B → B} {u : A → Fin m → B}
    (hv : Causal v u) (x : A) (hk : k ≤ m) :
    applyEach (fun j : Fin k => change (j.castLE hk) (v _)) (x,zeros (Fin m → B)) =
      (x, fun i => if i.val < k then u x i else zeros B) := by
  induction k with
  | zero =>
    simp [applyEach]
  | succ k ih =>
    have h := ih (Nat.le_of_succ_le hk)
    simp only [applyEach,List.finRange_succ_last,List.foldl_append,List.foldl_cons,
      List.foldl_map,List.foldl_nil]
    simp only [applyEach] at h
    erw [h]
    let i : Fin m := ⟨k,hk⟩
    let y : Fin m → B := fun j => if j.val < k then u x j else zeros B
    change change i (v i) (x,y) = _
    have hv' : v i (rest i (x,y)) = u x i := hv i x _ (fun j hj => if_pos hj)
    have hy : y i = zeros B := if_neg (Nat.lt_irrefl _)
    simp only [change,hv',hy,xorSubset_zero]
    refine Prod.ext rfl ?_
    funext j
    by_cases hj : j = i
    · subst j
      simp [i]
    · have hne : j.val ≠ k := fun he => hj (Fin.ext he)
      dsimp only
      rw [Function.update_of_ne hj]
      simp only [y,show j.val < k ↔ j.val < k+1 from by omega]

@[inline] def build (e : Pos B ≃ Fin b) {u : A → Fin m → B}
    {v : ∀ i : Fin m, A × Outside m i B → B} (c : ∀ i, Code (v i) n)
    (hv : Causal v u) : Code u (m*(9*n+7*b)) := by
  let t (i : Fin m) := fill i (c i) e
  have ht (i : Fin m) : Size (t i) (9*n+7*b) := ((c i).write_size e).view _
  refine ⟨Plan.clean (pool _ _ t (fun i => (ht i).space)),?_,
    Plan.clean_cost (pool_size _ ht le_rfl)⟩
  apply Plan.clean_has (pool_move _ (fun i => fill_has i (c i) e))
  intro x
  simpa only [Fin.castLE_refl,Fin.isLt,if_true] using advance hv x (le_refl m)

end Gaps

end UnitaryQFT.Preprocessing.Wired
