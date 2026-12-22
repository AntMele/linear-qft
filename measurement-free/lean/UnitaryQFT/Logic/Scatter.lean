import UnitaryQFT.Logic.Use
import UnitaryQFT.Logic.Slot

/-! A sparse matrix is supplied as a list of edges. For each edge, we add the source word to its destination modulo the size of the register. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A I : Type} [Reg A] [Fintype I] [DecidableEq I] {s k : ℕ}

def deposit (s : ℕ) (i : I) (r : Read A (Word s)) : Circuit (A × (I → Word s)) :=
  slot i ((Plan.fromRead (wordOrder s) r).act (wordOrder s) (add s))

theorem deposit_size (s : ℕ) (i : I) (r : Read A (Word s)) :
    Size (deposit s i r) (133*s+1) :=
  (((Plan.read_cost (wordOrder s) r).act (add_size s) (wordOrder s)).slot i).mono (by omega)

def scatter (s : ℕ) (d : Fin k → I) (r : Fin k → Read A (Word s)) : Plan A (I → Word s) :=
  Plan.clean (pool (1+s) k (fun j => deposit s (d j) (r j))
    (fun _ => le_rfl))

theorem scatter_cost (s : ℕ) (d : Fin k → I) (r : Fin k → Read A (Word s)) :
    (scatter s d r).Cost (k*(133*s+1)) :=
  Plan.clean_cost (pool_size _ (fun j => deposit_size s (d j) (r j)) (by omega))

variable [Fintype A] [DecidableEq A]

theorem deposit_has {r : Read A (Word s)} {f : A → Word s} (hr : Reads r f) (i : I) :
    Has (deposit s i r) (move fun z =>
      (z.1,fun j => z.2 j + if j = i then f z.1 else 0)) := by
  have ht := Plan.read_has (A:=A) (B:=Word s) hr (wordOrder s)
  have he := Plan.Computes.act (D:=Word s) ht (u:=fun x y => y+x) (add_has s) (wordOrder s)
  have ha := Has.slot (A:=A) (B:=Word s) (I:=I) (u:=fun a w => w + f a) he i
  apply ha.changeMove
  intro z
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

omit [Fintype A] [DecidableEq A] [Reg A] [Fintype I] in
theorem sum_updates (d : Fin k → I) (f : Fin k → A → Word s) (x : A) (y : I → Word s) :
    applyEach (fun l (z : A × (I → Word s)) =>
      (z.1,fun j => z.2 j + if j = d l then f l z.1 else 0)) (x,y) =
      (x,fun j => y j + ∑ l, if j = d l then f l x else 0) := by
  induction k generalizing y with
  | zero => simp [applyEach]
  | succ k ih =>
    simp only [applyEach,List.finRange_succ,List.foldl_cons,List.foldl_map]
    have he := ih (fun l => d l.succ) (fun l => f l.succ)
      (fun j => y j + if j = d 0 then f 0 x else 0)
    simp only [applyEach] at he
    rw [he]
    simp only [Fin.sum_univ_succ,add_assoc]

theorem scatter_has {r : Fin k → Read A (Word s)} {f : Fin k → A → Word s}
    (hr : ∀ i, Reads (r i) (f i)) (d : Fin k → I) :
    (scatter s d r).Computes (fun x j => ∑ i, if j = d i then f i x else 0) := by
  apply Plan.clean_has (pool_move _ (fun i => deposit_has (hr i) (d i)))
  intro x
  rw [sum_updates]
  simp

end UnitaryQFT.Preprocessing.Wired
