import UnitaryQFT.Product.MaskInput
import UnitaryQFT.Product.TinyWeights
import UnitaryQFT.Synthesis.LinearReadout

/-! Reduction from the QFT to the dyadic mask and the Boolean
circuit selecting Taylor terms. Only sufficiently large widths
matter since we pad the smaller inputs before calibration. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed
open Filter LinearQFT

def LinearSelection : Prop :=
  ∃ B : ℕ, ∀ᶠ s : ℕ in atTop,
    Tiny.Sampler s (8*paperWidth s) (paperWidth s) (B*s)

/-- Neither a cyclic circuit nor a full correction circuit is assumed. -/
def LocalPhases : Prop :=
  LinearSelection ∧ ∃ k : ℕ, 1048576 ≤ k ∧ k^12 ≤ 2^k ∧ TranscriptMask k

private theorem linear_cost {s B g c N : ℕ} (hs : 1 ≤ s) (hn : N ≤ 800*s) :
    Tiny.cost (B*s+3) + (g*s + 7000*N + 14 + (c*N+14)) ≤
      (1515*B + g + 800*c + 6000000)*s := by
  unfold Tiny.cost
  have hc := Nat.mul_le_mul_left c hn
  nlinarith only [hc,hn,hs]

theorem linear_trials (localPhases : LocalPhases) :
    ∃ A g : ℕ, 0 < A ∧ ∀ᶠ s : ℕ in atTop, Nonempty (Trial s (s/A) (g*s)) := by
  obtain ⟨⟨B,hsel⟩,k,hk,hb,hm⟩ := localPhases
  have hk' : 0 < k := by omega
  have hc : 0 < Fintype.card (Coord k) := by rw [Fintype.card_fin]; positivity
  have hd := loss_pos hk'
  obtain ⟨v,hv,hfirst⟩ := hm.dyadic (8*(2*loss k)) (by omega)
  let e := 16*(2*loss k + v)
  have he : 0 < e := by unfold e; omega
  have hL : 2*loss k ≤ firstLoss k e := Nat.le_add_right _ _
  obtain ⟨u,g,hu,hcorr⟩ := hfirst (8*firstLoss k e) (by omega)
  let A := 16*(firstLoss k e + u + v)
  have hA : 2 ≤ A := by unfold A; omega
  let c := multiplier k (Coord k)
  refine ⟨A,1515*B + g + 800*c + 6000000,by omega,?_⟩
  filter_upwards [hsel,hcorr,paper_sizes k hc,eventually_ge_atTop (4*e+A+18),
    width_large (16*firstLoss k e*Transfer.overhead (threshold k)),
    width_large (8*threshold k+1)] with s hsel' hcorr' dim hs hp₁ hp₂
  obtain ⟨p,q,a,j,z,hq,hpq,hps,_,hpow,hq',ha,hpa,hj,hcol,hi,hl,hr⟩ := dim
  have hp' : 0 < p := by omega
  haveI : NeZero p := ⟨hp'.ne'⟩
  have hw : 8*threshold k + 1 ≤ 2^p :=
    le_trans (by omega : 8*threshold k + 1 ≤ p) (Nat.lt_two_pow_self).le
  have hp : (2^p-2)+1+1 = 2^p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp'
    omega
  have hw' : 8*(Nat.log 2 s+1) ≤ p := by
    obtain ⟨hl,_,hw,_⟩ := paper_width_bounds (show 1 ≤ s by omega)
    have h₁ := (Nat.le_self_pow (by decide : 4 ≠ 0) (logSize s)).trans hw
    omega
  have hsize := Represent.shift_room (by omega : 4 ≤ s) hw' (C := Coord k)
    (a := a) (j := j) (by omega)
  have core := from_correlation hp (by omega) hsize hk' hu hv
    (le_refl e) (le_refl A) (by omega) (by omega) hl
    (by rw [hpq,hq] at hl hr ⊢; exact hcorr' a j hl hr)
  have tiny := Tiny.of_selection hp hpq hq' hpow hps (l := s/A)
    (by have : s/A ≤ s/2 := Nat.div_le_div_left hA (by decide); omega)
    (Tiny.Sampler.select hpq hq' hpow hps (g := B*s) (by rw [hpq,hq]; exact hsel'))
  obtain ⟨T⟩ := assemble hk hb hp (by omega) hpq ha hpa hj hcol hi he (by omega) core tiny
  have cost := linear_cost (B := B) (g := g) (c := c) (by omega : 1 ≤ s) hr.le
  rw [← Nat.add_assoc (g*s + 7000*bits p a j (Coord k) + 14)] at cost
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
