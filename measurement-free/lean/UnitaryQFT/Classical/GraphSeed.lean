import UnitaryQFT.Classical.GraphCost
import UnitaryQFT.Product.PaperSizes

/-! The graphs and tables chosen by finite search give the actual
checks of Appendix G at the paper's width. The exponential bound
counts candidate configurations, rectangle tests and vector tests,
not the cost of constructing the downstream gate list. -/
namespace UnitaryQFT.Preprocessing.Graph
open Product Product.Cyclic Product.Cyclic.Fixed
open Finset Matrix LinearQFT Modular Filter

variable {M p k a j z : ℕ} [NeZero M] [NeZero p]

/-- At every depth satisfying the size condition, the same check works
for every split of the weight between the two Fourier labels. -/
theorem network_screen_bits (hp : M+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (ha : a = 2^z * (2^k)^2) (hpa : p ≤ 2^(2*a)) (hj : 4*a*p < 2^j) :
      let F := Cyclic.flat M a j (network M p k)
      Fast p F (level 1 (2^k) ((2*k)^10) * Fixed.bits p a j (Coord k)) ∧
      ∀ u v : ℕ, u+v ≤ Fixed.bits p a j (Coord k) / Fixed.loss k →
      ∀ x y : Grid M (Fin (span a j) × Coord k),
        screens F.Aᵀ F.Bᵀ (support M p (Cyclic.threshold k) (span a j) u (Coord k))
          (support M p (Cyclic.threshold k) (span a j) v (Coord k)) (F.Uᵀ *ᵥ x) (F.Vᵀ *ᵥ y) := by
  have hc : Fintype.card (Coord k) = (2*k)^10 := Fintype.card_fin _
  let G := network M p k
  have hm := network_correct M hk hb ha hpa
  refine ⟨(flat_fast hp a j G).mono ?_,fun u v h x y => ?_⟩
  · rw [bits_eq, show p*span a j*Fintype.card (Coord k) =
        Fintype.card (Coord k)*(span a j*p) by ring,hc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  · obtain ⟨ht,hs⟩ := rate (by omega : 0 < k) le_rfl hc hj h
    apply Check.screen
    intro l hl m hv
    exact flat_kills hp hk hb le_rfl hc G (by rw [ha]; positivity) hm ht hs l m
      (support_weight _ hl _ hv)


/-- The constants k, Fixed.loss k and the arithmetic multiplier are chosen
before the input size s. For all sufficiently large s, the construction
uses fewer than 800s array bits and tests a constant fraction of them. -/
theorem seed_search :
    ∃ k L : ℕ, 0 < Fixed.loss k ∧ ∀ᶠ s : ℕ in atTop,
      ∃ (M p a j : ℕ) (_ : NeZero M) (_ : NeZero p),
        let N := Fixed.bits p a j (Coord k)
        let F := Cyclic.flat M a j (network M p k)
        p = 8*paperWidth s ∧ M+1 = 2^p ∧ 400*s ≤ N ∧ N < 800*s ∧
        trials M p (2^k) ((2*k)^10) a j ≤ 2^(L*s) ∧
        Fast p F (level 1 (2^k) ((2*k)^10) * N) ∧
        ∀ u v : ℕ, u+v ≤ N / Fixed.loss k →
        ∀ x y : Grid M (Fin (span a j) × Coord k),
          screens F.Aᵀ F.Bᵀ (support M p (Cyclic.threshold k) (span a j) u (Coord k))
            (support M p (Cyclic.threshold k) (span a j) v (Coord k)) (F.Uᵀ *ᵥ x) (F.Vᵀ *ᵥ y) := by
  obtain ⟨k,hk,hb⟩ := Net.available_scale.exists
  have hk' : 0 < k := by omega
  have hc : 0 < Fintype.card (Coord k) := by rw [Fintype.card_fin]; positivity
  refine ⟨k,scale (2^k) ((2*k)^10),loss_pos hk',?_⟩
  filter_upwards [paper_sizes k hc] with s h
  obtain ⟨p,q,a,j,z,hq,hpq,_,_,_,_,ha,hpa,hj,hcol,_,hl,hu⟩ := h
  have hq' : 0 < q := by rw [hq]; unfold paperWidth; positivity
  have hp' : 0 < p := by omega
  haveI : NeZero p := ⟨hp'.ne'⟩
  have hp : (2^p-2)+1+1 = 2^p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp'
    omega
  exact ⟨(2^p-2)+1,p,a,j,inferInstance,inferInstance,by rw [hpq,hq],hp,hl,hu,
    bound_seed hk' hp (by rw [ha]; positivity) hcol hu,network_screen_bits hp hk hb ha hpa hj⟩

end UnitaryQFT.Preprocessing.Graph
