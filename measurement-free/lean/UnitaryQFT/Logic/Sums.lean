import UnitaryQFT.Logic.Index
import UnitaryQFT.Logic.Scatter

/-! An arbitrary index type is sufficient for a sparse layer, provided we are given its ordering. Adding two arrays is the special case with two contributions to each output. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding
variable {A I J : Type} [Reg A] [Fintype I] [DecidableEq I] {s : ℕ}

def distribute (s : ℕ) (e : Index J) (d : J → I) (r : J → Read A (Word s)) :
    Plan A (I → Word s) := scatter s (d ∘ e.name) (r ∘ e.name)

theorem distribute_cost (s : ℕ) (e : Index J) (d : J → I) (r : J → Read A (Word s)) :
    (distribute s e d r).Cost (e.count*(133*s+1)) := scatter_cost _ _ _

theorem distribute_has [Fintype A] [DecidableEq A] [Fintype J] (e : Index J) (d : J → I)
    {r : J → Read A (Word s)} {f : J → A → Word s} (hr : ∀ i, Reads (r i) (f i)) :
    (distribute s e d r).Computes (fun x j => ∑ i, if j = d i then f i x else 0) := by
  convert scatter_has (fun i => hr (e.name i)) (d ∘ e.name) using 1
  funext x j
  exact (Equiv.sum_comp e.name (fun i => if j = d i then f i x else 0)).symm

def arrayPlus (s : ℕ) (e : Index I) : Plan (V I s × V I s) (V I s) :=
  distribute s (e.sum e) (Sum.elim id id)
    (fun i j => Sum.elim (fun l => .inr (.inl (l,j))) (fun l => .inr (.inr (l,j))) i)

theorem plus_cost (s : ℕ) (e : Index I) :
    (arrayPlus s e).Cost ((e.count+e.count)*(133*s+1)) := distribute_cost _ _ _ _

theorem plus_has (s : ℕ) (e : Index I) :
    (arrayPlus s e).Computes (fun z => z.1 + z.2) := by
  have he := distribute_has (e.sum e) (Sum.elim id id)
    (fun i => (reads_item i (Word s)).comp (reads_glue I I (Word s)))
  convert he using 1
  funext z i
  simp [Fintype.sum_sum_type]

end UnitaryQFT.Preprocessing.Wired
