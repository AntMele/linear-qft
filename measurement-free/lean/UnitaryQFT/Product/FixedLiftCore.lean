import UnitaryQFT.Product.BaseModes

/-! Appendix H. Use one graph of degree b² and four of degree b.
Each matching is shifted independently at each vertex. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.FixedLift
open Finset Base
open scoped Classical Real

variable {n p b g L : ℕ} [NeZero p] {I : Type} [Fintype I]

def network (σ : ∀ i, Fin (degree b i) → Equiv.Perm I)
    (s : ∀ i, I × Fin (degree b i) → ZMod p) (C : Type) : Net p b I C where
  src e := σ e.1 e.2
  shift e v := s e.1 (v,e.2)
  alpha _ _ := ∅
  beta _ _ := ∅

theorem spectral_exists [Nonempty I]
    (hp : p ≤ 2^(Fintype.card I)) (hb : b ≤ 2^L) (hg : 1224*(L+1) ≤ g)
    (σ : ∀ i, Fin (degree b i) → Equiv.Perm I) (hσ : ∀ i, Good (σ i)) (C : Type) :
    ∃ G : Net p b I C, G.spectral g := by
  have hd (i : Fin 5) : degree b i ≤ (2^L)^2 := by
    refine Fin.cases ?_ (fun _ => ?_) i
    · simpa only [degree,Fin.cases_zero] using Nat.pow_le_pow_left hb 2
    · simp only [degree,Fin.cases_succ]
      exact hb.trans (Nat.le_self_pow (by decide) _)
  choose s hs using fun i => (hσ i).modes (σ i) hp (hd i) hg
  refine ⟨network σ s C,Net.spectral_of_modes _ ?_⟩
  intro i k x hx
  exact hs i k x hx

end UnitaryQFT.Product.Cyclic.FixedLift
