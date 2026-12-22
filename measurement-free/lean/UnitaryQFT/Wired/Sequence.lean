import UnitaryQFT.Wired.Pool

/-! The scan prints each component into its own slice of the work register. Products of diagonal entries only depend on how often each pair of input words is used. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A : Type} [Reg A] {k b n : ℕ}

theorem split_pool {f : Fin (k+1) → Circuit A} {U V : Sq A} [Fintype A]
    (h : ∀ i, (f i).aux ≤ b) (hu : Has (f 0) U)
    (hv : Has (pool b k (fun i => f i.succ) (fun i => h i.succ)) V) :
    Has (pool b (k+1) f h) (V*U) := by
  have he : b+k*b ≤ (k+1)*b := by rw [Nat.succ_mul,add_comm]
  refine ((hu.reserve b (h 0)).seq hv).replace (t:=pool b (k+1) f h) he ?_
  intro n p
  simp only [pool,seq,reserve,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
  apply congrArg₂ (· ++ ·)
  · apply congrArg (f 0).emit
    refine layout_ext (fun _ => rfl) ?_
    intro i
    apply congrArg p.aux
    apply Fin.ext
    change 0*b+i.val = i.val
    simp
  · apply congrArg (fun t => (List.finRange k).flatMap t)
    funext j
    apply congrArg (f j.succ).emit
    refine layout_ext (fun _ => rfl) ?_
    intro i
    apply congrArg p.aux
    apply Fin.ext
    change (j.val+1)*b+i.val = b+(j.val*b+i.val)
    rw [Nat.succ_mul]
    omega

variable [Fintype A] [DecidableEq A]

theorem pool_diagonal {f : Fin k → Circuit A} {u : Fin k → A → ℂ}
    (h : ∀ i, (f i).aux ≤ b) (hu : ∀ i, Has (f i) (diagonal (u i))) :
    Has (pool b k f h) (diagonal fun x => ∏ i, u i x) := by
  induction k with
  | zero =>
    rw [pool_zero]
    convert empty_has A using 1
  | succ k ih =>
    have ht := ih (f:=fun i => f i.succ) (u:=fun i => u i.succ)
      (fun i => h i.succ) (fun i => hu i.succ)
    have hc := split_pool h (hu 0) ht
    rw [diagonal_mul_diagonal] at hc
    convert hc using 1
    congr 1
    funext x
    rw [Fin.prod_univ_succ,mul_comm]

def applyEach (f : Fin k → A → A) : A → A :=
  fun x => (List.finRange k).foldl (fun z i => f i z) x

theorem pool_move {f : Fin k → Circuit A} {u : Fin k → A → A}
    (h : ∀ i, (f i).aux ≤ b) (hu : ∀ i, Has (f i) (move (u i))) :
    Has (pool b k f h) (move (applyEach u)) := by
  induction k with
  | zero =>
    rw [pool_zero]
    exact (empty_move A).changeMove (by intro x; simp [applyEach])
  | succ k ih =>
    have ht := ih (f:=fun i => f i.succ) (u:=fun i => u i.succ)
      (fun i => h i.succ) (fun i => hu i.succ)
    have hc := split_pool h (hu 0) ht
    rw [move_mul] at hc
    exact hc.changeMove (by intro x; simp [applyEach,List.finRange_succ,List.foldl_map])

end UnitaryQFT.Preprocessing.Wired
