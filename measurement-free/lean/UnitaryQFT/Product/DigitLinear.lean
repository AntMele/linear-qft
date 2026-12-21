import UnitaryQFT.Product.DigitEncoding
import UnitaryQFT.Product.LabelLinear
import UnitaryQFT.Product.BandLinear

/-! One constant bounds the ratio of the sampler cost to the register
width for all sufficiently large widths. Combining this construction
with the masking circuit gives a linear-size product phase. -/
noncomputable section
namespace UnitaryQFT
namespace Product.Cyclic.Fixed
open Filter Tiny

/-- Both the random bits and the reversible computation selecting
the Taylor terms fit in a linear budget. -/
theorem linear_selection : LinearSelection := by
  obtain ⟨C,hC⟩ := readAt_linear
  refine ⟨258*C+16000000,?_⟩
  filter_upwards [paper_growth 16,eventually_ge_atTop (17:ℕ)] with s hbig hs
  have hl : 4 ≤ logSize s := by
    have hh : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
    omega
  obtain ⟨_,hl',hq,hu,_⟩ := paper_width_bounds (show 1 ≤ s by omega)
  have h₀ : 4 ≤ paperWidth s := hl.trans
    ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hq)
  have hw : 8*paperWidth s ≤ s := by
    have ha := (Nat.pow_le_pow_left hl' 4).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 16))
    omega
  have hc := send_cost rfl rfl hw hs (hC (s:=64*s) rfl (by omega))
  have hd := draw rfl rfl h₀ hw trial (coin_width rfl h₀ hw)
    (trial_error rfl rfl h₀ hw hl) hc (send_encodes rfl rfl hw) (hC rfl (by omega))
  obtain ⟨t,ht,r,f,hr,hf,hg⟩ := hd
  have hcost : 200*s + (4*(C*(64*s))+15000000*s) + 2*(C*s) + 298400*s + 180 ≤
      (258*C+16000000)*s := by nlinarith only [hs]
  exact ⟨t,ht.trans hcost,r,f,hr,hf,hg.mono hcost⟩

theorem local_phases : LocalPhases :=
  local_of_selection linear_selection

theorem product_linear : ∃ g : ℕ, ProductPhaseBound g :=
  product_of_local local_phases

end Product.Cyclic.Fixed
end UnitaryQFT
