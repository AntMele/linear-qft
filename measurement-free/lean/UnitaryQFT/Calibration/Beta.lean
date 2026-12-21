import UnitaryQFT.Calibration.Fourier
import UnitaryQFT.Synthesis.LinearReadout

/-! Exact dyadic polynomial for the normalized trace against the QFT.
With s even, the factor 1/√Q is a power of two. -/
namespace UnitaryQFT.Preprocessing.Calibration.Fourier
open LinearQFT LinearQFT.Circuit Exact Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {s n w a d g C p : ℕ}

open Twirl

theorem scale_even (h : 2 ∣ s) : sc s = ((2:ℂ)^(s/2))⁻¹ := by
  obtain ⟨k,rfl⟩ := h
  rw [sc, mul_comm 2 k,pow_mul,Real.sqrt_sq (by positivity),Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simp

def exponent (s d : ℕ) := d+(s+s/2)

def coefficients (gs : List (Gate (s+w+a))) : Run.Charged (Poly s) :=
  let T := table gs
  let V := tab gs.length T.out
  ⟨V.out,T.cost+V.cost⟩

theorem coefficients_out (gs : List (Gate (s+w+a))) :
    (coefficients gs).out = collect (table gs).out := tab_out _ _

theorem overlap_eq (hs : 3 ≤ s) (h : 2 ∣ s) (gs : List (Gate (s+w+a))) :
    eval (coefficients gs).out (exponent s gs.length) = overlap (core gs) := by
  rw [coefficients_out,exponent,collect_eval hs,sumPhase,overlap,Matrix.trace]
  simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,qft_apply,table_entry,
    star_mul',scale_even h,pow_add,Finset.sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [Complex.star_def,map_inv₀,map_pow,map_ofNat]
  ring

theorem mass_bound (h : 2 ∣ s) (gs : List (Gate (s+w+a))) :
    mass (coefficients gs).out (exponent s gs.length) ≤ 4*(2:ℝ)^(s/2) := by
  rw [coefficients_out,exponent]
  apply (collect_mass (stable gs) _).trans_eq
  rw [div_eq_iff (by positivity),mul_assoc 4,←pow_add]
  obtain ⟨k,rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  congr 2
  omega

theorem count (gs : List (Gate (s+w+a))) :
    (coefficients gs).cost = Seed.tabulationCost s gs + price s gs.length := by
  simp only [coefficients,table_count,tab_cost]

theorem budget (C : ℕ) :
    ∃ K : ℕ, ∀ {p w a : ℕ},
      let s := subword (Seed.exponent C) p
      2*divisor (Seed.exponent C) ≤ p+1 → s+w+a ≤ C*s →
      ∀ gs : List (Gate (s+w+a)), gs.length ≤ C*s →
      (coefficients gs).cost ≤ K*2^p := by
  obtain ⟨k,hk⟩ := price_budget (Seed.exponent C) C
  refine ⟨1+k,?_⟩
  intro p w a s hp hw gs hg
  have hs : s ≤ p+1 := (Nat.le_mul_of_pos_left _ (divisor_pos _)).trans (subword_bounds hp).2.1
  have hc : Seed.tabulationCost s gs ≤ 2^p := by
    have hh := (subword_bounds hp).1
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ s+w+a by omega)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul he he)).trans
      ((Seed.table_exp gs (by unfold s; omega) hw hg).trans (simulation_exponents hp).1)
  rw [count,add_mul,one_mul]
  exact Nat.add_le_add hc (hk hp (hg.trans (Nat.mul_le_mul_left _ hs)))

theorem available :
    ∃ N C : ℕ, ∀ s : ℕ, (∃ h : ℕ, s = 2^h) → N ≤ s →
      ∃ w a : ℕ, s+w+a ≤ C*s ∧ ∃ gs : List (Gate (s+w+a)), gs.length ≤ C*s ∧
        9/10 ≤ ‖overlap (core gs)‖ := by
  obtain ⟨b,hb⟩ := Readout.groups
  obtain ⟨g,hg⟩ := Product.Cyclic.Fixed.product_linear
  have ht := overlap_of_erasure hg (Readout.linear_erasure hb)
  generalize 9*(6*(131000000+(4*b+10000))+5*g+24) = D at ht
  refine ⟨2^(Readout.threshold+16),1+2*D,?_⟩
  intro s hs hl
  obtain ⟨w,hw,U,hU,hβ⟩ := ht s hs hl
  obtain ⟨gs,hg',he⟩ := listed hU
  refine ⟨w,D*s,?_,gs,?_,?_⟩
  · rw [add_mul,mul_assoc,one_mul]; omega
  · rw [add_mul,mul_assoc,one_mul]; omega
  · rw [he]; exact hβ

end UnitaryQFT.Preprocessing.Calibration.Fourier
