import UnitaryQFT.GraphProgram.Plan
import UnitaryQFT.Classical.GraphSeed

/-! The data returned by the searches meet the same simultaneous screening guarantee used in Appendix G. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

open Product Fixed Finset Matrix LinearQFT Modular Filter

def Screens (s k : ℕ) (b : Plan (places s) k) : Prop :=
  let p := places s
  let M := modulus s
  let N := Fixed.bits p b.a b.j (Coord k)
  let F := b.stages.flat M
  Fast p F (level 1 (2^k) ((2*k)^10) * N) ∧
  ∀ u v : ℕ, u+v ≤ N / Fixed.loss k →
  ∀ x y : Grid M (Fin (span b.a b.j) × Coord k),
    screens F.Aᵀ F.Bᵀ (support M p (Cyclic.threshold k) (span b.a b.j) u (Coord k))
      (support M p (Cyclic.threshold k) (span b.a b.j) v (Coord k)) (F.Uᵀ *ᵥ x) (F.Vᵀ *ᵥ y)

theorem plan_screen {k s : ℕ} (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (h : Good s k (plan s k).out.a (plan s k).out.j) : Screens s k (plan s k).out := by
  dsimp only [Screens, plan] at *
  rw [flat_eq]
  exact network_screen_bits (mod_eq s) hk hb (z:=(params s k).1) rfl
    h.2.2.2.2.1 h.2.2.2.2.2.1

theorem compiled :
    ∃ k L : ℕ, 0 < Fixed.loss k ∧ ∀ᶠ s in atTop,
      let b := (plan s k).out
      (plan s k).cost ≤ 2^(L*s) ∧ Good s k b.a b.j ∧ Screens s k b := by
  obtain ⟨k,hk,hb⟩ := Net.available_scale.exists
  have hk' : 0 < k := by omega
  refine ⟨k,budget k,loss_pos hk',?_⟩
  filter_upwards [plan_cost hk'] with s h
  exact ⟨h.2,h.1,plan_screen hk hb h.1⟩

end UnitaryQFT.Preprocessing.Graph.Program
