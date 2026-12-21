import UnitaryQFT.Frontier.MarcusSpielmanSrivastava

/-! The bipartite graph family of Marcus, Spielman and Srivastava
provides every size needed in the recursion. We use only regularity,
a two-coloring, and the bound on the nontrivial Rayleigh quotients. -/
namespace UnitaryQFT.Product.Cyclic.Base
open Matrix

def GraphFamily : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ i : ℕ,
    ∃ (G : SimpleGraph (Fin (2^(i+1)*d))) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree d ∧ ∃ c : G.Coloring Bool, ∀ f : Fin (2^(i+1)*d) → ℝ,
      (∑ v, f v = 0) →
      (∑ v, (if c v then (1:ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ 2 * Real.sqrt ((d:ℝ)-1) * (f ⬝ᵥ f)

theorem graph_family : GraphFamily := by
  intro d hd i
  obtain ⟨G,dec,_,hr⟩ := Cslib.Ramanujan.exists_bipartite_ramanujan_family hd i
  exact ⟨G,dec,hr⟩

end UnitaryQFT.Product.Cyclic.Base
