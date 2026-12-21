import UnitaryQFT.Product.FixedTrial

/-! A single family of cyclic checks has both constant relative weight
and linear arithmetic cost. The construction is independent of the two
phase synthesis estimates in Appendix G. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed
open Finset Matrix LinearQFT Modular Filter

variable {M p k a j z : ℕ} [NeZero M] [NeZero p]

/-- At every depth satisfying the size condition, the same check works
for every split of the weight between the two Fourier labels. -/
theorem screen_bits (hp : M+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (ha : a = 2^z * (2^k)^2) (hpa : p ≤ 2^(2*a)) (hj : 4*a*p < 2^j) :
    ∃ G : ∀ i : ℕ, Net p (2^k) (Fin i) (Coord k),
      let F := flat M a j G
      Fast p F (level 1 (2^k) ((2*k)^10) * bits p a j (Coord k)) ∧
      ∀ u v : ℕ, u+v ≤ bits p a j (Coord k) / loss k →
      ∀ x y : Grid M (Fin (span a j) × Coord k),
        screens F.Aᵀ F.Bᵀ (support M p (threshold k) (span a j) u (Coord k))
          (support M p (threshold k) (span a j) v (Coord k)) (F.Uᵀ *ᵥ x) (F.Vᵀ *ᵥ y) := by
  have hc : Fintype.card (Coord k) = (2*k)^10 := Fintype.card_fin _
  obtain ⟨G,hm⟩ := FixedLift.dyadic_tests (M := M) Base.graph_family.matchings hk hb hc ha hpa
  refine ⟨G, (flat_fast hp a j G).mono ?_,fun u v h x y => ?_⟩
  · rw [bits_eq, show p*span a j*Fintype.card (Coord k) =
        Fintype.card (Coord k)*(span a j*p) by ring,hc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  · obtain ⟨ht,hs⟩ := rate (by omega : 0 < k) le_rfl hc hj h
    apply Check.screen
    intro l hl m hv
    exact flat_kills hp hk hb le_rfl hc G (by rw [ha]; positivity) hm ht hs l m
      (support_weight _ hl _ hv)


/-- The constants k, loss k and the arithmetic multiplier are chosen
before the input size s. For all sufficiently large s, the construction
uses fewer than 800s array bits and tests a constant fraction of them. -/
theorem fixed_rate :
    ∃ k : ℕ, 0 < loss k ∧ ∀ᶠ s : ℕ in atTop,
      ∃ (M p a j : ℕ) (_ : NeZero M) (_ : NeZero p)
        (G : ∀ i : ℕ, Net p (2^k) (Fin i) (Coord k)),
        let N := bits p a j (Coord k)
        let F := flat M a j G
        M+1 = 2^p ∧ 400*s ≤ N ∧ N < 800*s ∧
        Fast p F (level 1 (2^k) ((2*k)^10) * N) ∧
        ∀ u v : ℕ, u+v ≤ N / loss k →
        ∀ x y : Grid M (Fin (span a j) × Coord k),
          screens F.Aᵀ F.Bᵀ (support M p (threshold k) (span a j) u (Coord k))
            (support M p (threshold k) (span a j) v (Coord k)) (F.Uᵀ *ᵥ x) (F.Vᵀ *ᵥ y) := by
  obtain ⟨k,hk,hb⟩ := Net.available_scale.exists
  have hk' : 0 < k := by omega
  have hc : 0 < Fintype.card (Coord k) := by rw [Fintype.card_fin]; positivity
  refine ⟨k,loss_pos hk',?_⟩
  filter_upwards [eventual_dyadic_sizes k hc (by decide : 0 < 1)] with s h
  obtain ⟨p,q,a,j,z,hq,hpq,_,_,_,_,_,ha,hpa,hj,_,_,hl,hu⟩ := h
  have hq' : 0 < q := by rw [hq]; positivity
  have hp' : 0 < p := by omega
  haveI : NeZero p := ⟨hp'.ne'⟩
  have hp : (2^p-2)+1+1 = 2^p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp'
    omega
  obtain ⟨G,ht⟩ := screen_bits hp hk hb ha hpa hj
  exact ⟨(2^p-2)+1,p,a,j,inferInstance,inferInstance,G,hp,hl,hu,ht⟩

end UnitaryQFT.Product.Cyclic.Fixed
