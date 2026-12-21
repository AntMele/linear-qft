import UnitaryQFT.Product.Unconditional
import UnitaryQFT.Product.RecursiveTrial

/-! Plug the sampled networks into the cyclic trial. No graph, table
or screening hypotheses are needed. The implementation and residual
estimates for the arithmetic and phase subroutines remain separate. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Shifts
open scoped Classical
variable {m p a j u v h d l s L B c b r : ℕ} [NeZero p]

def sampled_trial (hp : m+1+1 = 2^p) (ha : 0 < a)
    (ht : u+v ≤ capacity (span a j*p) j)
    (hj : 4*columns (span a j) (coordinate (span a j*p)) ≤ 2^p)
    (hh : 0 < h) (hd : 4*span a j*p*(Fintype.card (coordinate (span a j*p)) * 2) ≤ d*h)
    (x y : Shift s → Grid (m+1) (Fin (span a j) × (coordinate (span a j*p))))
    (R : Labels (m+1) p (span a j) →
         Labels (m+1) p (span a j) → ℂ)
    (hR : ∀ x y, ‖R x y‖ ≤ 1) (hr : ∀ x y, ‖R x y - 1‖ ≤ 1/4)
    (hS : ∀ y, tail (cut (m+1) p (span a j) u) (fun z => R z y) ≤
        1/(2:ℝ)^(l+3))
    (hT : ∀ x, tail (cut (m+1) p (span a j) v) (R x) ≤
        1/(2:ℝ)^(l+3+depthCost (coordinate (span a j*p)) d h u))
    (f : Labels (m+1) p (span a j) →
         Labels (m+1) p (span a j) → Word B)
    (e : Word (p*columns (span a j) (coordinate (span a j*p))) ≃ (Fin (columns (span a j) (coordinate (span a j*p))) → Word p))
    (arith : let F := checks (m+1) p a j
             Computes (address (residues (m+1) e) (substituted F.Aᵀ F.Bᵀ
               (fun z => F.Uᵀ *ᵥ x z) (fun z => F.Vᵀ *ᵥ y z) f)) c)
    {U : Sq (Word B)} (hu : Compiles U b)
    (hcore : ∀ x y, ‖U (f x y) (f x y) - wave x y * R x y‖ ≤ 1/(2:ℝ)^(l+3))
    {Z : Sq (Shift s)} (hz : Compiles Z r)
    (hcor : ∀ z, ‖Z z z * wave (x z) (y z) - χ (z.1*z.2)‖ ≤ 1/(2:ℝ)^(l+3))
    (size : r+averageCost b c B (p*columns (span a j) (coordinate (span a j*p))) ≤ L) :
    Trial s l L := by
  have hD : 4 ≤ modulusCut (span a j*p) := by
    have hq := scale_min (span a j*p)
    exact (show 4 ≤ scale (span a j*p) by omega).trans
      ((Nat.le_self_pow (by decide : 12 ≠ 0) _).trans (Nat.le_self_pow (by decide : 10 ≠ 0) _))
  have hsupp := support_size (t := u) hp hD hh hd
  exact Check.trial (checks (m+1) p a j) hp hj x y
    (kills hp ha j) (fun _ hl _ hm => (support_weight _ hl _ hm).trans ht)
    R hR hr hS hT f e arith hu hcore hz hcor size (tail_budget l hsupp)

end UnitaryQFT.Product.Cyclic.Sample
