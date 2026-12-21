import UnitaryQFT.Product.ModularAddress
import UnitaryQFT.Product.RecursiveTrial

/-! The reversible implementation of the recursive trial for fixed degree.
The cost per input bit depends only on the degree and the size of the
coordinate alphabet, even as the word width and tree depth grow. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Shifts Modular
open scoped Classical
variable {m p k g a j u v h d l s L b r : ℕ} [NeZero p] {C : Type} [Fintype C]
  [DecidableEq C]

def multiplier (k : ℕ) (C : Type) [Fintype C] :=
  (33 + 2 * Modular.factor (2^k) (Fintype.card C))*Fintype.card C

abbrev Words (p n : ℕ) (C : Type) [Fintype C] := W p (Fin (positions n C))

theorem overhead (n p b k : ℕ) (C : Type) [Fintype C] :
    let g := Modular.factor (2^k) (Fintype.card C)*(p*n*Fintype.card C)
    averageCost b (g+5) (2*p*positions n C) (p*columns n C) =
      b+multiplier k C*(n*p)+14 := by
  simp only [averageCost,positions,columns,multiplier]
  ring

/-- All arithmetic, seed rejection and uncomputation are included.
The two inputs to the test only need to be projections of the data. -/
theorem wired_trial (hp : m+1+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (hg : g ≤ k^2) (hc : Fintype.card C = (2*k)^10)
    (G : ∀ i : ℕ, Net p (2^k) (Fin i) C) (ha : 0 < a) (hm : localTests (m+1) a g G)
    (ht : u+v < 4^j) (hs : density k g * (u+v) ≤ span a j * p)
    (hj : 4*columns (span a j) C ≤ 2^p)
    (hh : 0 < h) (hd : 4*span a j*p*(Fintype.card C * 2) ≤ d*h)
    {x y : Shift s → Grid (m+1) (Fin (span a j) × C)}
    (hx : Wired p x) (hy : Wired p y)
    (R : Grid (m+1) (Fin (positions (span a j) C)) →
         Grid (m+1) (Fin (positions (span a j) C)) → ℂ)
    (hR : ∀ x y, ‖R x y‖ ≤ 1) (hr : ∀ x y, ‖R x y - 1‖ ≤ 1/4)
    (hS : ∀ y, tail (support (m+1) p (threshold k) (span a j) u C) (fun z => R z y) ≤
        1/(2:ℝ)^(l+3))
    (hT : ∀ x, tail (support (m+1) p (threshold k) (span a j) v C) (R x) ≤
        1/(2:ℝ)^(l+3+depthCost C d h u))
    {U : Sq (Words p (span a j) C × Words p (span a j) C)} (hu : Compiles U b)
    (hcore : ∀ x y, ‖U (enc p x,enc p y) (enc p x,enc p y) - wave x y * R x y‖ ≤
        1/(2:ℝ)^(l+3))
    {Z : Sq (Shift s)} (hz : Compiles Z r)
    (hcor : ∀ z, ‖Z z z * wave (x z) (y z) - χ (z.1*z.2)‖ ≤ 1/(2:ℝ)^(l+3))
    (size : r+(b+multiplier k C*(span a j*p)+14) ≤ L) :
    Nonempty (Trial s l L) := by
  obtain ⟨e,w,_,hw,harith⟩ := flat_address hp a j G hx hy
  refine ⟨recursive_trial hp hk hb hg hc G ha hm ht hs hj hh hd x y R hR hr hS hT
    (Modular.bundle w) e harith (hu.view hw.symm) ?_ hz hcor ?_⟩
  · simpa only [submatrix_apply,Modular.bundle,Equiv.symm_apply_apply] using hcore
  · rw [overhead]
    exact size

end UnitaryQFT.Product.Cyclic.Fixed
