import UnitaryQFT.Inner.Residual

/-! The short batch and the Taylor correction use disjoint scratch registers. Their diagonal errors add, including when both circuits read the same input bits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

open Series Product.Cyclic.Fixed
variable {w h n t m s : ℕ}


variable {z : Setup} {C j g : ℕ} {X : Bootstrap.ProductList}
    {v : Series.Program (Shift w) w t m}

def combine (u : z.Room n (2*h)) (j : ℕ) (X : Bootstrap.ProductList)
    (v : Series.Program (Shift w) w t m) (k : ℕ) :=
  seq (major w u j X k) (Series.build (bothOrder w) v)

def ratio (z : Setup) (C j g : ℕ) :=
  (z.shortFactor C j+98)*3 + 891*(9*g+515+3+9*64)+129

theorem combined_size (q : Split w h n t m) (u : z.Fits n (2*h))
    (hx : Inner.Sized X (2*h) C) (hc : v.Cost (g*w)) (j k : ℕ) :
    Size (combine u.toRoom j X v k) (ratio z C j g*w) := by
  apply ((major_size w u hx j k).seq (Series.build_size (bothOrder w) hc)).mono
  unfold ratio Series.gates
  rw [add_mul _ _ w,add_mul _ _ w,add_assoc ((_+98)*3*w),mul_assoc _ n,mul_assoc _ 3]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    have := q.positive.1
    have he := q.total
    nlinarith
  · have := q.width
    have := q.positive.2.1
    ring_nf
    omega

theorem combined_has (q : Split w h n t m) (u : z.Fits n (2*h))
    (hx : X.Fits (2*h) C) (hj : Good C j) (hd : ∃ t, 2*h = 2^t)
    (hc : v.Computes (label (tailParts w h t))) :
    ∃ k < 2^(z.precision n (2*h)), Approx (combine u.toRoom j X v k)
      (fun x => χ (x.1*x.2)) (60/2^(z.precision n (2*h)) + 30/2^(4*w)) := by
  obtain ⟨k,hk,hv⟩ := major_has w u hx hj hd
  have he := hv.mul (build_has (bothOrder w) hc q.enough) (bothOrder w)
    (fun x => (norm_χ _).le)
  refine ⟨_,hk,?_⟩
  have ht (x : Shift w) : ideal (pieces h n x)*turn ((tailParts w h t).value x) = χ (x.1*x.2) := by
    rw [parts_eq q.bits q.total q.positive.1]
    exact split_phase (q.total.symm.trans (mul_comm n h)).le x
  simpa only [Function.comp_apply,ht] using he

theorem spend (z : Setup) (q : Split w h n t m) (hb : z.group^2*(s+7) ≤ w) :
    60/(2:ℝ)^(z.precision n (2*h)) + 30/(2:ℝ)^(4*w) ≤ 1/(2:ℝ)^s := by
  have hh : 0 < z.group^2 := pow_pos (show 0 < z.group from z.positive) _
  have ht : w ≤ n*(2*h) := by rw [←q.total];nlinarith
  have hl := le_of_mul_le_mul_left ((hb.trans ht).trans (z.precision_bounds n (2*h)).1) hh
  have hs : s+7 ≤ w := (Nat.le_mul_of_pos_left _ hh).trans hb
  calc
    _ ≤ (60:ℝ)/2^(s+7)+(30:ℝ)/2^(s+7) := by
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hl)) (div_le_div_of_nonneg_left
          (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
    _ ≤ 1/(2:ℝ)^s := by rw [pow_add];field_simp;norm_num

end Inner

end UnitaryQFT.Preprocessing.Wired
