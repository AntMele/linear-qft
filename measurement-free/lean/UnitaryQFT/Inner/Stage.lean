import UnitaryQFT.Inner.Export

/-! A single candidate supplies both the physical circuit and the classical simulation input. The outstanding inputs are a shorter list and a plan for the Taylor flags. -/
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

def candidate (s : ℕ) (u : z.Room n (2*h)) (j : ℕ) (X : Bootstrap.ProductList)
    (v : Series.Program (Shift w) w t m) (k : ℕ) :=
  exportList s (combine u j X v k)

theorem candidate_guarantee (q : Split w h n t m) (u : z.Fits n (2*h))
    (hx : X.Fits (2*h) C) (hj : Good C j) (hd : ∃ t, 2*h = 2^t)
    (hc : v.Computes (label (tailParts w h t))) (hg : v.Cost (g*w))
    {a : ℕ} (hs : s ≤ w) (hb : z.group^2*(a+7) ≤ w) :
    ∃ k < 2^(z.precision n (2*h)),
    let Y := candidate s u.toRoom j X v k
    2*s ≤ Y.width ∧ Y.width ≤ (ratio z C j g+100)*w ∧
      Y.gates.length ≤ (ratio z C j g+100)*w ∧
      ∀ x y, ‖Seed.diagonal s Y.gates x y - χ (x*y)‖ ≤ 1/(2:ℝ)^a := by
  obtain ⟨k,hk,hv⟩ := combined_has q u hx hj hd hc
  obtain ⟨hl,hu,he⟩ := export_size hs (combined_size (X:=X) (C:=C) q u ⟨hx.2.1,hx.2.2.1⟩ hg j k)
  exact ⟨k,hk,hl,hu,he,export_error hs (hv.weaken (spend z q hb))⟩

theorem smaller_seed :
    ∃ C j, Good C j ∧ ∀ b : ℕ, 1 ≤ b → ∃ X : Bootstrap.ProductList, X.Fits b C := by
  obtain ⟨g,hg⟩ := Product.Cyclic.Fixed.product_linear
  obtain ⟨j,hj⟩ := good_exists (2+2*g)
  refine ⟨_,j,hj,fun b hb => ?_⟩
  obtain ⟨a,ha,hh,l,hl,he⟩ := Seed.physical hg hb
  exact ⟨⟨a,l⟩,ha,hh,hl,he⟩

end Inner

end UnitaryQFT.Preprocessing.Wired
