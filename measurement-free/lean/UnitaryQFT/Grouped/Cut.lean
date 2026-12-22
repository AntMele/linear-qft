import UnitaryQFT.Grouped.Expansion

/-! The exponent cut in each group and the cut on their sum are separate. A term discarded by the latter has enough total degree to pay the whole precision budget. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Grouped

open Multiplicity
variable {p g k m K j : ℕ}

noncomputable section


open Select

def selected (z : Fin g → ℂ) (x : ListOf g p) :=
  if eligible (slots p) x then term z x else 0

theorem degree_zero (x : ListOf g p) : degree x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_le_zero ((entry_le (values x) i).trans h.le))
  · rintro rfl
    simp [degree,values]

theorem constant_term (z : Fin g → ℂ) : term z (0 : ListOf g p) = 1 := by
  simp [term,degree,values,weight,inverses]

theorem constant_split (p : ℕ) (z : Fin g → ℂ) :
    1 + (∑ x : ListOf g p, selected z x) =
      ∑ x : ListOf g p, if degree x ≤ slots p then term z x else 0 := by
  classical
  have he : (1:ℂ) = ∑ x : ListOf g p, if x = 0 then (1:ℂ) else 0 := by simp
  rw [he,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · subst x
    simp [selected,eligible,constant_term,(degree_zero _).mpr rfl]
  · have hh : 0 < degree x := Nat.pos_of_ne_zero (mt (degree_zero x).mp hx)
    simp [selected,eligible,hx,hh]

theorem cut_error (hp : 2 ≤ p) (hg : g ≤ 2^p) {z : Fin g → ℂ} (h : Small p z) :
    ‖1+(∑ x : ListOf g p, selected z x) - ∑ x : ListOf g p, term z x‖ ≤
      2/(2:ℝ)^(64*2^p) := by
  rw [constant_split,←sum_sub_distrib,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ (2:ℝ)^(64*2^p))).trans ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (envelope hp hg h)
  intro x _
  split
  · rw [sub_self,norm_zero,zero_mul];positivity
  · next hx =>
    rw [zero_sub,norm_neg]
    have hq : 2^p ≤ p*degree x :=
      (Sampling.budget hp).lower.trans (Nat.mul_le_mul_left p (le_of_not_ge hx))
    refine mul_le_mul (term_le _ _) (pow_le_pow_right₀ (by norm_num) ?_) (by positivity)
      (norm_nonneg _)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hq

end

end Grouped

end UnitaryQFT.Preprocessing.Wired
