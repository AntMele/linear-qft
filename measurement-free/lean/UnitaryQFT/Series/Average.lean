import UnitaryQFT.Series.Mass

/-! The final random word pays the remaining power of two. Its finite length introduces at most one unit of rounding error, independently of the chosen positions. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Series

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny
open scoped Real Classical
variable {A : Type} {s m t k d K : ℕ}

namespace Parts
variable (p : Parts A t)


theorem average_step {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (f : X × Y → Prop) (g : X → ℝ) (e : ℝ)
    (h : ∀ x, |sampleMean (fun y => f (x,y)) - g x| ≤ e) :
    |sampleMean f - (∑ x, g x)/(Fintype.card X:ℝ)| ≤ e := by
  have hx : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hf : sampleMean f = (∑ x, sampleMean (fun y => f (x,y))) / Fintype.card X := by
    simp only [sampleMean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
    ring
  rw [hf,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hx,div_le_iff₀ hx]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa [mul_comm] using (sum_le_sum (s:=univ) (fun x _ => h x)))

theorem mass_left (h : p.Enough s m d) (hk : k ≤ K) (hk' : 0 < k)
    (x : A) (v : Data s t K) (hv : p.valid x k v) :
    p.exactWeight x m k v = 1/(2:ℝ)^p.left m k v := by
  have he : p.left m k v + fee s t m k = p.exponent k v.1 + digitPower k v.2 :=
    Nat.sub_add_cancel ((p.charge h hk hk' hv.1).trans (Nat.le_add_right _ _))
  have hi : p.left m k v + (2*t*k + 2*k*(logSize s+6) + (m+3*k)) =
      p.exponent k v.1 + digitPower k v.2 := by
    rw [←he,fee]; ring
  rw [exactWeight,mass,if_pos hv.1,digitWeight,if_pos hv.2]
  have hw := congrArg (fun n : ℕ => (2:ℝ)^n) hi
  dsimp only at hw
  rw [pow_add,pow_add _ (2*t*k+_),pow_add _ (2*t*k),pow_add _ (p.exponent k v.1)] at hw
  field_simp
  linear_combination hw

theorem fixed_average (h : p.Enough s m d) (hk : k ≤ K) (hk' : 0 < k)
    (x : A) (v : Data s t K) :
    |sampleMean (fun u : Word (32*s) => p.accepts x m k (v,u)) - p.exactWeight x m k v| ≤
      1/(2:ℝ)^(32*s) := by
  by_cases hv : p.valid x k v
  · rw [p.mass_left h hk hk' x v hv]
    simpa only [accepts,hv,true_and] using lowDraw_error (p.left m k v) (32*s)
  · have hh : p.exactWeight x m k v = 0 := by
      by_cases ha : p.active x k v.1
      · have hb : ¬ digitPass k v.2 := fun hb => hv ⟨ha,hb⟩
        simp [exactWeight,digitWeight,hb]
      · simp [exactWeight,mass,ha]
    simp [hh,sampleMean,accepts,hv,hit]

theorem expected (h : p.Enough s m d) (hk : k ≤ 2^m) (hk' : 0 < k) (x : A) :
    |sampleMean (p.accepts (s:=s) (K:=2^m) x m k) -
      (p.value x)^k * (∑ z : Digits s k, digitWeight k z) * 2^(m+3*k)| ≤
        1/(2:ℝ)^(32*s) := by
  rw [←p.exact_average x hk]
  exact average_step _ _ _ (p.fixed_average h hk hk' x)

end Parts

end Series

end UnitaryQFT.Preprocessing.Wired
