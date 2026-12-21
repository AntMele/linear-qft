import UnitaryQFT.Synthesis.LabelWords

/-! The two uses of a product phase in Appendix I are both covered by
Appendix G for the nonuniform quantum resource bounds. -/
noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit Finset Twirl Shifts Dyadic
open scoped Matrix.Norms.L2Operator

variable {N b g p q r : ℕ}

theorem layer_accuracy (hr : r ≤ 2^p) (hq : p+9 ≤ q) :
    (r:ℝ) * (1/(2:ℝ)^q) ≤ 1/320 := by
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h : r * 320 ≤ 2^q := by
    calc
      _ ≤ 2^p * 2^9 := Nat.mul_le_mul hr (by decide)
      _ = 2^(p+9) := (pow_add _ _ _).symm
      _ ≤ 2^q := Nat.pow_le_pow_right (by decide) hq
  exact_mod_cast h

def LabelErasureBound (N b : ℕ) :=
  ∀ p : ℕ, N ≤ p → Erases (wordWidth p) (pairIndex p + 1) (b*2^p)

private theorem overlap_at_power_strong (hp : 16 ≤ p) (h : LocalPhaseBound (2^p) g)
    (he : Erases (wordWidth p) (pairIndex p + 1) (b*2^p)) :
    ∃ X : Sq (Word (2^p)), Compiles X ((6*b+5*g+24)*2^p) ∧ 9/10 ≤ ‖overlap X‖ := by
  obtain ⟨hq,heven,hs,hlarge,_,_,hw,_⟩ := parameters hp
  let q := wordWidth p
  let r := pairIndex p+1
  have hb : p+9 ≤ q := by
    rw [← pow_succ', Nat.clog_pow _ _ (by decide)] at hw
    unfold q
    omega
  have hr : r ≤ 2^p := by
    rw [← hs]
    exact (by omega : r ≤ 2*r).trans (Nat.le_mul_of_pos_left _ hq)
  have hlen : 2*q ≤ 2^p := by
    rw [← hs,mul_comm 2 q]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc := (h.layer hq (by omega : q ≤ 2^p) r).mono le_rfl (layer_accuracy hr hb)
  have ht := words_of_erasure he hc
  have hf : ApproxBlock (products q r) (r*(g*(2*q))) (1/160) :=
    (h.layer (by omega : 1 ≤ 2*q) hlen r).mono le_rfl
      ((layer_accuracy hr (by omega : p+9 ≤ 2*q)).trans (by norm_num))
  have hd : 4 ≤ q*(2*r) := by rw [show q*(2*r) = _ from hs]; omega
  have hl : 8 * Nat.clog 2 (2*(q*(2*r))) ≤ q := by
    rw [show q*(2*r) = _ from hs]
    unfold q
    omega
  obtain ⟨X,hx,hβ⟩ := core_overlap heven hq hd hl ht hf
  have hc' : Compiles X ((6*b+5*g+24)*(q*(2*r))) := by
    apply hx.mono
    rw [← hs]
    unfold q r
    exact le_of_eq (by ring)
  rw [← hs]
  exact ⟨X,hc',hβ⟩

theorem overlap_at_power (hp : 16 ≤ p) (h : LocalPhaseBound (2^p) g)
    (he : Erases (wordWidth p) (pairIndex p + 1) (b*2^p)) :
    ∃ X : Sq (Word (2^p)), Compiles X ((6*b+5*g+24)*2^p) ∧ 1/2 ≤ ‖overlap X‖ := by
  obtain ⟨X,hX,hβ⟩ := overlap_at_power_strong hp h he
  exact ⟨X,hX,(by norm_num : (1:ℝ)/2 ≤ 9/10).trans hβ⟩

theorem overlap_of_erasure (h : ProductPhaseBound g) (he : LabelErasureBound N b) :
    FourierOverlapBound (2^(N+16)) (9*(6*b+5*g+24)) := by
  rintro _ ⟨p,rfl⟩ hP
  have hn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hP
  have hp : 16 ≤ p := by omega
  obtain ⟨_,⟨w,hw,U,hU,rfl⟩,hβ⟩ :=
    overlap_at_power_strong hp (h.localize _) (he p (by omega))
  rw [Nat.mul_assoc 9]
  have h9 := Nat.le_mul_of_pos_left ((6*b+5*g+24)*2^p) (by decide : 0 < 9)
  exact ⟨w,hw.trans h9,U,(Alphabet.of_gates hU).mono le_rfl h9,hβ⟩

theorem circuit_bounds_of_erasure (h : ProductPhaseBound g) (he : LabelErasureBound N b) :
    CircuitBounds :=
  circuit_bounds_of_subwords h (overlap_of_erasure h he)

end UnitaryQFT
