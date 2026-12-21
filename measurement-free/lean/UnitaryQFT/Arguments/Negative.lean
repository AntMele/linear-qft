import UnitaryQFT.Arguments.Mask

/-! Subtract one word from each zero register to negate the entire array. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

variable {A I : Type} [Reg A] [Fintype I] [DecidableEq I] {s k : ℕ}

def withdraw (s : ℕ) (i : I) (r : Read A (Word s)) : Circuit (A × (I → Word s)) :=
  slot i ((Plan.fromRead (wordOrder s) r).act (wordOrder s) (subtract s))

theorem withdraw_size (s : ℕ) (i : I) (r : Read A (Word s)) :
    Size (withdraw s i r) (601*s+7) :=
  (((Plan.read_cost (wordOrder s) r).act (subtract_size s) (wordOrder s)).slot i).mono (by omega)

def debit (s : ℕ) (d : Fin k → I) (r : Fin k → Read A (Word s)) : Plan A (I → Word s) :=
  Plan.clean (pool (1+s) k (fun j => withdraw s (d j) (r j))
    (fun _ => le_rfl))

theorem debit_cost (s : ℕ) (d : Fin k → I) (r : Fin k → Read A (Word s)) :
    (debit s d r).Cost (k*(601*s+7)) :=
  Plan.clean_cost (pool_size _ (fun j => withdraw_size s (d j) (r j)) (by omega))

variable [Fintype A] [DecidableEq A]

theorem withdraw_has {r : Read A (Word s)} {f : A → Word s} (hr : Reads r f) (i : I) :
    Has (withdraw s i r) (move fun z =>
      (z.1,fun j => z.2 j + if j = i then -f z.1 else 0)) := by
  have ht := Plan.read_has (A:=A) (B:=Word s) hr (wordOrder s)
  have he := Plan.Computes.act (D:=Word s) ht (u:=fun x y => y-x) (subtract_has s) (wordOrder s)
  have ha := Has.slot (A:=A) (B:=Word s) (I:=I) (u:=fun a w => w - f a) he i
  apply ha.changeMove
  intro z
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = i
  · subst j
    simp [sub_eq_add_neg]
  · simp [h]

theorem debit_has {r : Fin k → Read A (Word s)} {f : Fin k → A → Word s}
    (hr : ∀ i, Reads (r i) (f i)) (d : Fin k → I) :
    (debit s d r).Computes (fun x j => ∑ i, if j = d i then -f i x else 0) := by
  apply Plan.clean_has (pool_move _ (fun i => withdraw_has (hr i) (d i)))
  intro x
  rw [sum_updates d (fun i a => -f i a)]
  simp


def negRows (e : Index I) (s : ℕ) : Plan (V I s) (V I s) :=
  debit s e.name (fun i => itemRead (e.name i))

theorem negRows_cost (e : Index I) (s : ℕ) :
    (negRows e s).Cost (e.count*(601*s+7)) := debit_cost _ _ _

theorem negRows_has (e : Index I) (s : ℕ) :
    (negRows e s).Computes (fun z => -z) := by
  convert debit_has (fun i => reads_item (e.name i) (Word s)) e.name using 1
  funext x j
  rw [Equiv.sum_comp e.name (fun i => if j = i then -x i else 0)]
  simp

end Arguments

end UnitaryQFT.Preprocessing.Wired
