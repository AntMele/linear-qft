import UnitaryQFT.Product.FixedLift

/-! Every base size used by the recursion is a dyadic multiple of both
degrees. We need the mixing bound only for these sizes. The same binary
port table can then be used throughout the recursion. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.FixedLift
open scoped Classical

variable {M p a z k : ℕ} [NeZero M] [NeZero p] {C : Type} [Fintype C]

theorem dyadic_graphs
    (family : ∀ d : ℕ, 3 ≤ d → ∀ i : ℕ, Base.ExistsAt d (2^i*d))
    (hk : 1048576 ≤ k) (ha : a = 2^z * (2^k)^2) (hp : p ≤ 2^(2*a)) (C : Type) :
    ∃ G : ∀ i : ℕ, Net p (2^k) (Fin i) C, Port.mixing a (k^2) G := by
  have hb : 3 ≤ 2^k := by
    exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : 3 ≤ (2^k)^2 := hb.trans (Nat.le_self_pow (by decide) _)
  have hg : 1224*(k+1) ≤ k^2 := by
    nlinarith only [hk,Nat.mul_le_mul_right k hk]
  have he (i : ℕ) : ∃ G : Net p (2^k) (Fin (half a i)) C, G.Mix (k^2) := by
    have hh : half a i = 2^(z+i+1) * (2^k)^2 := by
      rw [half,ha,pow_succ,pow_add]
      ring
    have hs : half a i = 2^(z+i+1+k) * 2^k := by
      rw [hh,pow_add _ (z+i+1) k,sq,← mul_assoc]
    have hn : 0 < half a i := by rw [hh]; positivity
    have hp' : p ≤ 2^(half a i) :=
      hp.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by positivity)))
    exact graph_exists hn hp' le_rfl hg
      (by rw [hs]; exact family _ hb _) (by rw [hh]; exact family _ hd _) C
  have all (n : ℕ) : ∃ G : Net p (2^k) (Fin n) C, (∃ i : ℕ, n = half a i) → G.Mix (k^2) := by
    by_cases h : ∃ i : ℕ, n = half a i
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨G,hG⟩ := he i
      exact ⟨G,fun _ => hG⟩
    · exact ⟨⟨fun _ => Equiv.refl _,fun _ _ => 0,fun _ _ => ∅,fun _ _ => ∅⟩,
        fun hh => (h hh).elim⟩
  choose G hG using all
  exact ⟨G,fun i => hG _ ⟨i,rfl⟩⟩

theorem dyadic_tests
    (family : ∀ d : ℕ, 3 ≤ d → ∀ i : ℕ, Base.ExistsAt d (2^i*d))
    (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k) (hc : Fintype.card C = (2*k)^10)
    (ha : a = 2^z * (2^k)^2) (hp : p ≤ 2^(2*a)) :
    ∃ G : ∀ i : ℕ, Net p (2^k) (Fin i) C, localTests M a (k^2) G := by
  obtain ⟨G,hm⟩ := dyadic_graphs family hk ha hp C
  obtain ⟨A,hA⟩ := Port.design M hk hb hc G hm
  exact ⟨fun n => Port.assign (G n) A,hA⟩

end UnitaryQFT.Product.Cyclic.FixedLift
