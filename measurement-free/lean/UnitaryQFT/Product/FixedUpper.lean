import UnitaryQFT.Product.FixedTrial
import UnitaryQFT.Synthesis.LinearReadout

/-! Reduction from the QFT to two local amplitude estimates in Appendix G.
Only the large-width regime is needed. We pad smaller inputs before
calibration, so the error and cost statements hold at every width. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed
open Filter LinearQFT

/-- At the chosen logarithmic word width, the two local circuits must use
a common linear budget and achieve exponential accuracy. -/
def LocalPhases : Prop :=
  ∃ k e b A B : ℕ, 1048576 ≤ k ∧ k^12 ≤ 2^k ∧ 0 < e ∧ 0 < b ∧ 0 < A ∧
    ∀ᶠ s : ℕ in atTop, ∀ (m p q : ℕ) [NeZero p], q = 2^widthIndex b s → p = 8*q →
      m+1+1 = 2^p → Correction s p (m+1) q (s/A) (B*s) ∧
        ∀ a j, 400*s ≤ bits p a j (Coord k) → bits p a j (Coord k) < 800*s →
          Masked m p k a j e (s/A) (B*s)

theorem linear_trials (localPhases : LocalPhases) :
    ∃ A g : ℕ, 0 < A ∧ ∀ᶠ s : ℕ in atTop, Nonempty (Trial s (s/A) (g*s)) := by
  obtain ⟨k,e,b,A,B,hk,hb,he,hb',hA,hcircuits⟩ := localPhases
  have hc : 0 < Fintype.card (Coord k) := by
    have hk' : 0 < k := by omega
    rw [Fintype.card_fin]; positivity
  let c := multiplier k (Coord k)
  refine ⟨A,2*B + 800*c + 14,hA,?_⟩
  filter_upwards [hcircuits,eventual_dyadic_sizes k hc hb',eventually_ge_atTop (4*e)]
    with s hci hd hs
  obtain ⟨p,q,a,j,z,hq,hpq,_,_,_,_,_,ha,hpa,hj,hcol,hi,hl,hu⟩ := hd
  have hq' : 0 < q := by rw [hq]; positivity
  have hp' : 0 < p := by omega
  haveI : NeZero p := ⟨hp'.ne'⟩
  have hp : (2^p-2)+1+1 = 2^p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp'
    omega
  obtain ⟨tiny,core⟩ := hci _ p q hq hpq hp
  obtain ⟨T⟩ := assemble hk hb hp hq' hpq ha hpa hj hcol hi he
    (by omega) (core a j hl hu) tiny
  have cost : B*s+(B*s+c*bits p a j (Coord k)+14) ≤ (2*B+800*c+14)*s := by
    have h := Nat.mul_le_mul_left c hu.le
    nlinarith only [h,show 1 ≤ s by omega]
  exact ⟨{ T with size := T.size.trans cost }⟩

theorem product_of_local (h : LocalPhases) :
    ∃ g : ℕ, ProductPhaseBound g := by
  obtain ⟨A,g,hA,he⟩ := linear_trials h
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨factor (N+A) g,Raw.suffices ?_⟩
  intro s l hs _
  have hn : N ≤ s := (show N ≤ N+A by omega).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < l+1)).trans hs)
  have hl : l ≤ s/A := by
    rw [Nat.le_div_iff_mul_le hA,mul_comm]
    exact (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_succ l)).trans hs
  obtain ⟨q⟩ := hN s hn
  obtain ⟨z,hz,U,hU,herr⟩ := q.compile
  exact ⟨z,hz,U,hU,fun x => (herr x).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hl))⟩

theorem bounds_of_local (h : LocalPhases) : CircuitBounds := by
  obtain ⟨_,hg⟩ := product_of_local h
  exact circuit_bounds_of_product hg

end UnitaryQFT.Product.Cyclic.Fixed
