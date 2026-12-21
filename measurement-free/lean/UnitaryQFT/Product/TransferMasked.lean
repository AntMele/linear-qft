import UnitaryQFT.Product.TransferSecond
import UnitaryQFT.Product.RepresentMasked

/-! Appendix G.4. The fixed-degree masked estimate follows from the
dyadic circuit and the two Fourier tails before its last correlation. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Matrix Cyclic Cyclic.Fixed Represent Residual
open scoped Classical ComplexConjugate

theorem masked_second {m p k a j e l g rx ry : ℕ} [NeZero p]
    (hp : m+1+1 = 2^p) (hw : 8*Cyclic.threshold k ≤ m+1)
    (hsize : 256 * positions (span a j) (Coord k) ≤ 2^p)
    (hx : rx + 2*((l+4) + overhead (Cyclic.threshold k)*positions (span a j) (Coord k)) ≤
      Fixed.bits p a j (Coord k)/firstLoss k e)
    (hy : ry + 2*((l+4+Fixed.bits p a j (Coord k)/e) +
      overhead (Cyclic.threshold k)*positions (span a j) (Coord k)) ≤ Fixed.bits p a j (Coord k)/(2*Fixed.loss k))
    (A : Double p k a j → Double p k a j → ℂ)
    (ha : ∀ x y, ‖A x y‖ ≤ 1) (hb : ∀ x y, ‖A x y - 1‖ ≤ 1/16)
    (hm : ∀ y, ∑ u, ‖coeff (fun x => A x y) u‖ ≤ 1)
    (hX : ∀ y, tail (Mask.sparse (2*p) _ (dim (Cyclic.threshold k)/2) ((rx:ℝ)/2))
      (fun x => A x y) ≤ 1/(2:ℝ)^(l+5))
    (hY : ∀ x, ∑ v ∈ univ \ Mask.sparse (2*p) _ (dim (Cyclic.threshold k)) ry,
      ‖coeff (A x) v‖^2 ≤ 1/(2:ℝ)^(l+4+Fixed.bits p a j (Coord k)/e))
    {U : Sq (Double p k a j × Double p k a j)} (hu : Compiles U g)
    (hc : ∀ x y, ‖U (x,y) (x,y) - wave x y * Residual.second A x y‖ ≤ 1/(2:ℝ)^(l+3)) :
    Masked m p k a j e l (g + 7000*Fixed.bits p a j (Coord k) + 14) := by
  have hD : 0 < Cyclic.threshold k := by unfold Cyclic.threshold; positivity
  obtain ⟨h₁,h₂⟩ := second_bounds ha hb
  obtain ⟨h₃,h₄⟩ := second_mass hm ha
  obtain ⟨h₅,h₆⟩ := second_tails (fun _ hu _ hv => difference hu hv) A hm hX hY
  refine Represent.masked hp hsize (second A) h₁ h₂ ?_ ?_ hu hc
  · apply left_budget (r:=rx) hp hD hw hx h₃
    intro Y
    refine (h₅ Y).trans_eq ?_
    rw [show l+5 = (l+3+1)+1 by omega,pow_succ]
    ring
  · have hh : l+3+Fixed.bits p a j (Coord k)/e+1 = l+4+Fixed.bits p a j (Coord k)/e := by omega
    apply right_budget (r:=ry) hp hD hw (by rw [hh]; exact hy) h₄
    intro X
    rw [hh]
    exact h₆ X

end UnitaryQFT.Product.Transfer
